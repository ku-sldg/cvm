From RocqCandy Require Import All.
From CoplandSpec Require Import Term_Defs Attestation_Session Interface.Interface.
From CoplandManifestTools Require Import Manifest.
From CVM Require Import IO_Utils AM_Manager Sidecar.

Definition generate_ASP_dispatcher' (am : Manifest) (ats : Attestation_Session) (aspBin : FS_Location) (t : Term) (par : ASP_PARAMS) (rawEv : RawEv) : Result RawEv DispatcherErrors :=
  let (aspid, args) := par in
  (* Side-car ASPs (reserved prefix "cvm:") are served by the CVM itself,
     before the manifest is consulted, so a manifest cannot shadow one. *)
  if is_sidecar_asp aspid then sidecar_dispatch am ats aspBin t par rawEv else
  let asps := am.(asps) in
    (* check is the ASPID is available *) 
    if (in_dec_set aspid asps)
    then 
      (* Resolved by the same function cvm:stack measures with (Sidecar.v). *)
      let asp_path := resolve_asp_location am aspBin aspid in
        let asp_req := (mkASPRReq aspid args rawEv) in
        let js_req := to_JSON asp_req in
        let resp_res :=
          (resstr <- make_fs_request asp_path (to_string js_req) ;;
           from_string resstr) in
        match resp_res with
        | res js_resp =>
            match from_JSON js_resp with
            | res r => 
                let '(mkASPRResp succ bs) := r in
                res bs
            | err msg => err (Runtime msg)
            end
        | err msg => err (Runtime msg)
        end
    else err Unavailable.

(* This function will be a dispatcher for either local ASPS to CakeMLCallback, or pass them off to the ASP_Server *)
Definition generate_ASP_dispatcher `{HID : DecEq ID_Type} (am : Manifest) (al : Attestation_Session) (aspBin : FS_Location) (t : Term)
    : (ASPCallback DispatcherErrors) :=
  (generate_ASP_dispatcher' am al aspBin t). 

(* [t] is the term of the request being served: side-car ASPs can digest it.
   The session context the CVM runs with is the caller's plus the built-in
   side-car typing (merge_sidecar_context); handle_AM_request has already
   rejected a caller context that conflicts with it. *)
Definition session_config_compiler (conf : AM_Manager_Config) (ats : Attestation_Session) (t : Term) : Session_Config :=
let '(mkAM_Man_Conf man aspBin) := conf in
{|
  session_plc := (Session_Plc ats) ;
  session_context := merge_sidecar_context (ats_context ats) ;
  asp_cb     := (generate_ASP_dispatcher man ats aspBin t) ;
  plc_map     := (Plc_Mapping ats);
  pubkey_map  := (PubKey_Mapping ats);
  policy   := (man_policy man);
|}.

Definition session_config_decompiler (sc : Session_Config) : Attestation_Session :=
{|
  Session_Plc := (session_plc sc) ;
  Plc_Mapping := (plc_map sc) ;
  PubKey_Mapping := (pubkey_map sc) ;
  ats_context := (session_context sc)
|}.