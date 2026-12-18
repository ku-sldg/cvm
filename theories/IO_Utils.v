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

Definition start_par_subprocess (loc:Loc) (p:Plc) (e:Evidence) (t:Term) : CVM unit :=
  cfg <- CVM_ask ;;cvm
  let req := mkSubprocReq (cc_am_conf cfg)
               (mkPRReq (session_config_decompiler (cc_session cfg)) p e t) in
  match spawn_cvm_process loc (to_string (to_JSON req)) with
  | res _ => CVM_ret tt
  | err s => CVM_fail (dispatch_error (Runtime s))
  end.

(* [p], [e] and [t] name the branch started at [loc]; Cvm_Axioms ties the
   collected evidence to running it. *)
Definition collect_par_subprocess (loc:Loc) (p:Plc) (e:Evidence) (t:Term)
    : Result Evidence CVM_Error :=
  match (s <- collect_cvm_process loc ;;
         js <- from_string s ;;
         resp <- from_JSON js ;;
         res (prresp_Evidence resp)) with
  | res ev => res ev
  | err s => err (dispatch_error (Runtime s))
  end.

Definition do_start_par_thread (loc:Loc) (p:Plc) (e:Evidence) (t: Term) : CVM unit :=
  start_par_subprocess loc p e t.
Hint Unfold do_start_par_thread : cvm.
