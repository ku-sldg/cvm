From RocqCandy Require Import All.
From RocqJSON Require Import JSON.
From CoplandSpec Require Import System_Types Interface.Interface.
From CoplandManifestTools Require Import Manifest.
From CVM Require Import Impl St Session_Config_Compiler AM_Manager Sidecar.
From EasyBakeCakeML Require Import CakeML_Stdlib.All.

Local Open Scope string_scope.

(* Returns true if the term contains a bpar node anywhere in its structure *)
Fixpoint term_has_bpar (t : Term) : bool :=
  match t with
  | asp _           => false
  | att _ t'        => term_has_bpar t'
  | lseq t1 t2      => orb (term_has_bpar t1) (term_has_bpar t2)
  | bseq _ t1 t2    => orb (term_has_bpar t1) (term_has_bpar t2)
  | bpar _ _ _      => true
  end.

(* CVM startup file path written before bpar execution begins.
   The parallel_vm_thread stub reads this to locate the CVM binary and
   session configuration needed to launch a subprocess CVM instance. *)
Definition CVM_STARTUP_FILE : string := "/tmp/cvm_startup.json".

(* Build the startup JSON containing all configuration a subprocess CVM
   needs: the binary path, manifest, ASP binary directory, and att_sess. *)
Definition build_startup_json
    (conf : AM_Manager_Config)
    (att_sess : Attestation_Session)
    (cvm_bin : string) : JSON :=
  JSON_Object [
    ("cvm_binary",  JSON_String cvm_bin);
    ("manifest",    to_JSON (am_manager_manifest conf));
    ("asp_bin",     JSON_String (am_manager_asp_bin conf));
    ("att_sess",    to_JSON att_sess)
  ].

(** * Certified responses (SELFCERT, RUN_CERTIFIED)

    One term runs and is signed; its evidence is PAYLOAD.  CERT and PROTOCOL
    are cut from it with the evidence-size functions the proofs reason about,
    so no client needs to count slots.  A plain RUN is unchanged. *)
Definition STR_CERT : string := "CERT".
Definition STR_PROTOCOL : string := "PROTOCOL".

Record CertifiedRunResponse := mkCRResp {
  crresp_action   : string ;
  crresp_success  : bool ;
  crresp_payload  : Evidence ;   (* what the CVM ran and signed *)
  crresp_cert     : Evidence ;   (* the certification branch *)
  crresp_protocol : Evidence ;   (* the caller's term's evidence; empty for SELFCERT *)
}.

Definition certified_response_to_JSON (r : CertifiedRunResponse) : JSON :=
  JSON_Object [
    (STR_TYPE, JSON_String STR_RESPONSE) ;
    (STR_ACTION, JSON_String (crresp_action r)) ;
    (STR_SUCCESS, JSON_Boolean (crresp_success r)) ;
    (STR_PAYLOAD, to_JSON (crresp_payload r)) ;
    (STR_CERT, to_JSON (crresp_cert r)) ;
    (STR_PROTOCOL, to_JSON (crresp_protocol r)) ].

(* Drop the outer signature event and its slot. *)
Definition strip_sig_slot (e : Evidence) : Result (RawEv * EvidenceT) string :=
  let '(evc r et) := e in
  match et, r with
  | asp_evt _ _ et', _ :: rest => res (rest, et')
  | _, _ => err "certified evidence does not end in a signature"
  end.

(* RUN_CERTIFIED: under the signature sits split_evt BRANCH T. *)
Definition split_certified_run (G : GlobalContext) (e : Evidence)
    : Result (Evidence * Evidence) string :=
  '(rest, et') <- strip_sig_slot e ;;
  match et' with
  | split_evt lt rt =>
      nl <- et_size G lt ;;
      nr <- et_size G rt ;;
      '(lraw, rraw) <- peel_n_rawev nl rest ;;
      '(rraw', leftover) <- peel_n_rawev nr rraw ;;
      match leftover with
      | [] => res (evc lraw lt, evc rraw' rt)
      | _ => err "certified evidence has slots beyond its type"
      end
  | _ => err "certified run evidence is not a split under the signature"
  end.

(* SELFCERT: everything under the signature is the certificate. *)
Definition split_selfcert (e : Evidence) : Result (Evidence * Evidence) string :=
  '(rest, et') <- strip_sig_slot e ;;
  res (evc rest et', mt_evc).

Definition warn_bpar_without_binary (term : Term) (cvm_binary_opt : option string) : unit :=
  if term_has_bpar term then
    match cvm_binary_opt with
    | Some _ => tt
    | None =>
      TextIO.printLn_err
        "WARNING: term contains bpar but --cvm_binary was not provided; \
         parallel branches will return an error."
    end
  else tt.

Definition handle_certified
    (conf : AM_Manager_Config)
    (cvm_binary_opt : option string)
    (jsreq : JSON)
    (action : string)
    : Result string string :=
  '(mkPRReq att_sess req_plc init_ev term) <- from_JSON jsreq ;;
  _ <- check_sidecar_context (ats_context att_sess) ;;
  let is_self := if dec_eq action STR_SELFCERT then true else false in
  let _ := if is_self then tt else warn_bpar_without_binary term cvm_binary_opt in
  (* The caller's term is what cvm:input digests, whether or not it runs. *)
  let sc  := session_config_compiler conf att_sess term in
  let cvm_bin := match cvm_binary_opt with Some b => b | None => "" end in
  let cvm_bin_opt := if dec_eq cvm_bin "" then None else Some cvm_bin in
  let cfg := mk_cvm_cfg sc (am_manager_asp_bin conf) cvm_bin (am_manager_manifest conf) in
  let run_term :=
    if is_self
    then selfcert_term (am_manager_manifest conf) (am_manager_asp_bin conf) cvm_bin_opt
    else certified_term term in
  let run_ev := if is_self then mt_evc else init_ev in
  let '(cvm_resp, _) := build_cvm run_ev run_term cfg (mk_st [] 0) in
  match cvm_resp with
  | err e => err (CVM_Error_to_string e)
  | res ev =>
      '(cert, protocol) <-
        (if is_self then split_selfcert ev
         else split_certified_run (session_context sc) ev) ;;
      res (to_string (certified_response_to_JSON (mkCRResp action true ev cert protocol)))
  end.

(* Processes the request given by [reqstr] and returns a string (json response) value.
   [cvm_binary_opt] is the path to the CVM binary used to spawn parallel subprocess
   instances when the term contains a bpar node. *)
Definition handle_AM_request
    (conf : AM_Manager_Config)
    (cvm_binary_opt : option string)
    (reqstr : string)
    : Result string string :=
  jsreq <- from_string reqstr ;;
  action_str <- JSON_get_string STR_ACTION jsreq ;;
  if (dec_eq action_str STR_RUN) then
    (* Run the protocol *)
    '(mkPRReq att_sess req_plc init_ev term) <- from_JSON jsreq ;;
    (* A caller may not retype or re-dual a side-car ASP (Sidecar.v). *)
    _ <- check_sidecar_context (ats_context att_sess) ;;
    (* Warn if the term contains bpar but no cvm_binary was provided.
       The CVM_Config monad reader carries cvm_binary to start_par_subprocess;
       no startup file is written (Option B). *)
    let _ :=
      if term_has_bpar term then
        match cvm_binary_opt with
        | Some _ => tt
        | None =>
          TextIO.printLn_err
            "WARNING: term contains bpar but --cvm_binary was not provided; \
             parallel branches will return an error."
        end
      else tt
    in
    let sc  := session_config_compiler conf att_sess term in
    let cfg := mk_cvm_cfg sc
                 (am_manager_asp_bin conf)
                 (match cvm_binary_opt with Some b => b | None => "" end)
                 (am_manager_manifest conf) in
    let init_st := mk_st [] 0 in
    let '(cvm_resp, _) := build_cvm init_ev term cfg init_st in
    match cvm_resp with
    | err e => err (CVM_Error_to_string e)
    | res ev => res (to_string (to_JSON (mkPRResp true ev)))
    end
  else if (dec_eq action_str STR_RUN_CERTIFIED) then
    handle_certified conf cvm_binary_opt jsreq STR_RUN_CERTIFIED
  else if (dec_eq action_str STR_SELFCERT) then
    handle_certified conf cvm_binary_opt jsreq STR_SELFCERT
  else if (dec_eq action_str STR_NEGOTIATE) then
    err "Negotiate action not implemented yet"
  else if (dec_eq action_str STR_APPSUMM) then
    err "App summary action not implemented yet"
  else err ("Invalid request action: " ++ action_str).

Local Close Scope string_scope.