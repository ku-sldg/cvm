From RocqCandy Require Import All.
From RocqJSON Require Import JSON.
From CoplandSpec Require Import System_Types Interface.Interface.
From CoplandManifestTools Require Import Manifest.

Local Open Scope string_scope.

Record AM_Manager_Config := 
  mkAM_Man_Conf {
  am_manager_manifest   : Manifest ;
  am_manager_asp_bin    : FS_Location ;
  (* am_manager_ipport       : IP_Port ; *)
}.

Global Instance Jsonifiable_AM_Manager_Config `{Jsonifiable Manifest}
    : Jsonifiable AM_Manager_Config.
eapply Build_Jsonifiable with
(to_JSON := fun c =>
  JSON_Object
    [("manifest", to_JSON (am_manager_manifest c));
     ("asp_bin", JSON_String (am_manager_asp_bin c))])
(from_JSON := fun j =>
  man_js <- JSON_get_Object "manifest" j ;;
  asp_bin <- JSON_get_string "asp_bin" j ;;
  man <- from_JSON man_js ;;
  res (mkAM_Man_Conf man asp_bin));
solve_json.
Defined.

(* What a parent CVM hands the child it spawns for a bpar branch, on stdin. *)
Record CVM_Subprocess_Request :=
  mkSubprocReq {
  subproc_conf : AM_Manager_Config ;
  subproc_req  : ProtocolRunRequest ;
}.

Global Instance Jsonifiable_CVM_Subprocess_Request
    `{Jsonifiable AM_Manager_Config, Jsonifiable ProtocolRunRequest}
    : Jsonifiable CVM_Subprocess_Request.
eapply Build_Jsonifiable with
(to_JSON := fun r =>
  JSON_Object
    [("config", to_JSON (subproc_conf r));
     ("request", to_JSON (subproc_req r))])
(from_JSON := fun j =>
  conf_js <- JSON_get_Object "config" j ;;
  req_js <- JSON_get_Object "request" j ;;
  conf <- from_JSON conf_js ;;
  req <- from_JSON req_js ;;
  res (mkSubprocReq conf req));
solve_json.
Defined.

Record AM_Manager_St := 
  mkAM_Manager_St {
    am_manager_config : AM_Manager_Config;
  }.

Definition AM_Manager A := (Result (A * AM_Manager_St) string).
