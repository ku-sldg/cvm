From RocqCandy Require Import All.
From RocqJSON Require Import JSON.
From CoplandSpec Require Import System_Types Interface.Interface.
From CoplandManifestTools Require Import Manifest.
From CVM Require Import Impl St Session_Config_Compiler AM_Manager.

Local Open Scope string_scope.

Definition run_protocol (conf : AM_Manager_Config) (child_args : list string)
    (req : ProtocolRunRequest) : Result string string :=
  let '(mkPRReq att_sess _ init_ev term) := req in
  let cfg := mk_cvm_cfg (session_config_compiler conf att_sess) child_args in
  let '(cvm_resp, _) := build_cvm init_ev term cfg (mk_st [] 0) in
  match cvm_resp with
  | err e => err (CVM_Error_to_string e)
  | res ev => res (to_string (to_JSON (mkPRResp true ev)))
  end.

(* Processes the request given by [reqstr] and returns a string (json response) value *)
Definition handle_AM_request (conf : AM_Manager_Config)
    (child_args : list string) (reqstr : string) : Result string string :=
  jsreq <- from_string reqstr ;;
  action_str <- JSON_get_string STR_ACTION jsreq ;;
  if (dec_eq action_str STR_RUN) then
    req <- from_JSON jsreq ;;
    run_protocol conf child_args req
  else if (dec_eq action_str STR_NEGOTIATE) then
    err "Negotiate action not implemented yet"
  else if (dec_eq action_str STR_APPSUMM) then
    err "App summary action not implemented yet"
  else err ("Invalid request action: " ++ action_str).

Local Close Scope string_scope.
