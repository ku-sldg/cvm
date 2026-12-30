(** Abstract definitions of IO Stub signatures.  Functions with monadic 
    return types (i.e. do_start_par_thread) should be replaced by concrete monadic 
    functions in the target language upon extraction.  Alternatively,
    if the target language does not have built-in monadic support, one can
    instantiate a non-monadic version of the stub instead.

    The non-monadic stubs (i.e. doRemote_uuid) remain abstract (Admitted) in Coq 
    because they are either too low-level to reason about, or require external 
    IO capabilities not modeled first-class in our spec.  The abstract binary
    and EvidenceT value results support specification of correctness properties 
    for Appraisal.        
 *)
From CoplandSpec Require Import Term_Defs Attestation_Session Interface.Interface.
From RocqCandy Require Import StateMonad.
From CVM Require Import St AM_Manager.
From CVM Require Export IO_Axioms.

Definition make_JSON_Network_Request (ipport : IP_Port) (js : JSON) 
    : Result JSON string :=
  resstr <- make_network_request ipport (to_string js) ;;
  from_string resstr.

Definition fs_location_join (dir : FS_Location) (tail : FS_Location) : FS_Location :=
  dir ++ "/" ++ tail.

Definition make_JSON_FS_Location_Request (dir : FS_Location) (aspid : FS_Location) (js : JSON) : Result JSON string :=
  resstr <- make_fs_request (fs_location_join dir aspid) (to_string js) ;;
  from_string resstr.

(* The request a child CVM is given for the branch [t] on [e] at [p]. *)
Definition par_subprocess_request (cfg:CVM_Config) (p:Plc) (e:Evidence) (t:Term) : string :=
  to_string (to_JSON (mkPRReq (session_config_decompiler (cc_session cfg)) p e t)).

(* The command line that starts a child CVM configured as this one, reading
   its request on stdin. *)
Definition child_cvm_args (conf : AM_Manager_Config) : list string :=
  ["--log_level"; to_string (am_manager_log_level conf);
   "--manifest"; to_string (am_manager_manifest conf);
   "--asp_bin"; am_manager_asp_bin conf; "--stdin"].

(* Starts the branch and returns the handle to collect it with. *)
Definition start_par_subprocess (p:Plc) (e:Evidence) (t:Term) : CVM nat :=
  cfg <- CVM_ask ;;cvm
  match spawn_cvm_process (child_cvm_args (cc_am_conf cfg)) (par_subprocess_request cfg p e t) with
  | res h => CVM_ret h
  | err s => CVM_fail (dispatch_error (Runtime s))
  end.

Definition collect_par_subprocess (handle:nat) : Result Evidence CVM_Error :=
  match (s <- collect_cvm_process handle ;;
         js <- from_string s ;;
         resp <- from_JSON js ;;
         res (prresp_Evidence resp)) with
  | res ev => res ev
  | err s => err (dispatch_error (Runtime s))
  end.

Global Opaque par_subprocess_request.

Definition do_start_par_thread (p:Plc) (e:Evidence) (t: Term) : CVM nat :=
  start_par_subprocess p e t.
Hint Unfold do_start_par_thread : cvm.
