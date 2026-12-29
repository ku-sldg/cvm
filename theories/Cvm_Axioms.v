From RocqCandy Require Import All.
From CoplandSpec Require Import Attestation_Session.
From CVM Require Import IO_Utils Monad Impl.

(* Whether a spawn succeeds does not depend on the branch's location. *)
Axiom spawn_cvm_process_loc_irrel : forall l1 l2 bundle,
  spawn_cvm_process l1 bundle = spawn_cvm_process l2 bundle.

(* The child collected at [i] ran [t] on [e] at [p] from a fresh state whose
   first event id is [i]. *)
Axiom collect_par_subprocess_axiom : forall i t e p res,
  collect_par_subprocess i p e t = res ->
  forall st (sc : CVM_Config),
    st = {| st_trace := nil; st_evid := i |} ->
    session_plc (cc_session sc) = p ->
    exists st', build_cvm e t sc st = (res, st').

Global Opaque collect_par_subprocess.

Axiom do_remote_res_axiom : forall (cfg : CVM_Config) p e t res,
  do_remote (cc_session cfg) p e t = res ->
  forall st i,
    st = {| st_trace := nil; st_evid := i |} ->
    exists (cfg' : CVM_Config) st',
      build_cvm e t cfg' st = (res, st') /\
      session_plc (cc_session cfg') = p /\
      session_context (cc_session cfg') = session_context (cc_session cfg).
