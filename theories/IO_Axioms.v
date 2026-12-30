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
From CoplandSpec Require Import Term_Defs.
From RocqCandy Require Import StateMonad.
From CVM Require Import St.

Definition make_network_request (ipport : IP_Port) (str : string) 
    : Result string string. Admitted.

Definition make_fs_request (path : FS_Location) (str : string) : Result string string. Admitted.

Definition aspid_to_fs_location (aspid : ASP_ID) : FS_Location. Admitted.

(* The two halves of a bpar branch. The parent spawns a child CVM with
   command-line arguments [args] and writes [input], a serialised
   ProtocolRunRequest, to its stdin; the result is a handle for that child.
   Collect waits for the child behind [handle] and returns its stdout, a
   serialised ProtocolRunResponse. *)
Definition spawn_cvm_process (args : list string) (input : string)
    : Result nat string. Admitted.

Definition collect_cvm_process (handle : nat) : Result string string. Admitted.
