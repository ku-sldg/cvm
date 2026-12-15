(** The prov:* ids, served by the CVM itself (docs/prov_design.md): the
    dispatcher answers them before the manifest is consulted. *)
From RocqCandy Require Import All.
From RocqJSON Require Import JSON.
From CoplandSpec Require Import Term_Defs Attestation_Session Interface.Interface
  Built_In_Params JSON_Canonical Prov_Context.
From CoplandManifestTools Require Import Manifest.
From CVM Require Import IO_Utils.

Local Open Scope string_scope.
Local Open Scope map_scope.

(** The release this binary reports as prov:version.  Keep in step with meta.yml. *)
Definition CVM_VERSION : string := "0.6.0".

Definition prov_runtime {A} (r : Result A string) : Result A DispatcherErrors :=
  match r with
  | res a => res a
  | err m => err (Runtime ("prov: " ++ m))
  end.

(** * Startup values: fixed for the run, taken before any ASP executes. *)
Record Prov_Static := mkProvStatic {
  ps_self     : BS ;
  ps_version  : BS ;
  ps_manifest : BS ;
  ps_session  : BS ;
  ps_term     : BS ;
  ps_evidence : BS ;
}.

(* The CVM's own printing of a parsed input, keys sorted (JSON_Canonical.v):
   the bytes the input digests are over, and what [cvm --canonical] prints. *)
Definition canonical_string {A} `{Jsonifiable A} (x : A) : string :=
  to_string (JSON_canonicalize (to_JSON x)).

Definition canonical_digest {A} `{Jsonifiable A} (x : A) : BS :=
  digest_string (canonical_string x).

(* [t] and [e] are the request's term and evidence as written, before elaboration. *)
Definition compute_prov_static (am : Manifest) (ats : Attestation_Session)
    (t : Term) (e : Evidence) : Result Prov_Static string :=
  self <- digest_self tt ;;
  res (mkProvStatic self (b64_encode_string CVM_VERSION)
        (canonical_digest am) (canonical_digest ats)
        (canonical_digest t) (canonical_digest e)).

Definition prov_input_digest (ps : Prov_Static) (which : string) : Result BS string :=
  if dec_eq which prov_input_manifest then res (ps_manifest ps)
  else if dec_eq which prov_input_session then res (ps_session ps)
  else if dec_eq which prov_input_term then res (ps_term ps)
  else if dec_eq which prov_input_evidence then res (ps_evidence ps)
  else err ("prov:input: unknown input '" ++ which ++ "'").

(** * Resolution shared with the dispatcher: the binary measured is the binary executed. *)
Definition resolve_asp_location (am : Manifest) (aspBin : FS_Location)
    (aspid : ASP_ID) : FS_Location :=
  let rel := match (ASP_Mapping am) ![ aspid ] with
             | Some loc => loc
             | None => aspid_to_fs_location aspid
             end in
  fs_location_join aspBin rel.

(* The target must be in the manifest, exactly as its own dispatch requires. *)
Definition prov_asp_digest (am : Manifest) (aspBin : FS_Location) (args : ASP_ARGS)
    : Result BS DispatcherErrors :=
  target <- prov_runtime (JSON_get_string prov_asp_key args) ;;
  if in_dec_set target (asps am)
  then prov_runtime (digest_fs_location (resolve_asp_location am aspBin target))
  else err Unavailable.

(** Serves a prov:* id.  Returns the ASP's own RawEv, as an external ASP would
    over stdout; [bundle_asp] applies the EXTEND typing. *)
Definition prov_dispatch (am : Manifest) (aspBin : FS_Location) (ps : Prov_Static)
    (par : ASP_PARAMS) : Result RawEv DispatcherErrors :=
  let '(asp_paramsC aspid args) := par in
  if dec_eq aspid prov_self_aspid then res [ps_self ps]
  else if dec_eq aspid prov_version_aspid then res [ps_version ps]
  else if dec_eq aspid prov_input_aspid then
    which <- prov_runtime (JSON_get_string prov_input_key args) ;;
    d <- prov_runtime (prov_input_digest ps which) ;;
    res [d]
  else if dec_eq aspid prov_asp_aspid then
    d <- prov_asp_digest am aspBin args ;;
    res [d]
  else err Unavailable.

(* merge_prov_context and is_prov_asp: copland-spec Prov_Context.v, shared with the evidence tools. *)

Local Close Scope map_scope.
Local Close Scope string_scope.
