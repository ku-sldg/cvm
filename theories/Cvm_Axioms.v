From RocqCandy Require Import All.
From Stdlib Require Import FunctionalExtensionality.
From CoplandSpec Require Import Attestation_Session.
From CVM Require Import IO_Utils Monad Impl.

(* Spawning a branch never fails; its outcome arrives through collect. *)
Axiom spawn_cvm_process_axiom : forall loc bundle,
  spawn_cvm_process loc bundle = res tt.

Lemma start_par_subprocess_ret : forall i p e t,
  start_par_subprocess i p e t = CVM_ret tt.
Proof.
  intros; unfold start_par_subprocess.
  apply functional_extensionality; intros cfg;
  apply functional_extensionality; intros st; cbn.
  rewrite spawn_cvm_process_axiom; reflexivity.
Qed.

(* The child collected at [i] ran [t] on [e] at [p] from a fresh state whose
   first event id is [i]. *)
Axiom collect_par_subprocess_axiom : forall i t e p res,
  collect_par_subprocess i p e t = res ->
  forall st (sc : CVM_Config),
    st = {| st_trace := nil; st_evid := i |} ->
    session_plc (cc_session sc) = p ->
    exists st', build_cvm e t sc st = (res, st').

Global Opaque start_par_subprocess collect_par_subprocess.

Axiom do_remote_res_axiom : forall (cfg : CVM_Config) p e t res,
  do_remote (cc_session cfg) p e t = res ->
  forall st i,
    st = {| st_trace := nil; st_evid := i |} ->
    exists (cfg' : CVM_Config) st',
      build_cvm e t cfg' st = (res, st') /\
      session_plc (cc_session cfg') = p /\
      session_context (cc_session cfg') = session_context (cc_session cfg).
