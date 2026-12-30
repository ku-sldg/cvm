From RocqCandy Require Import All.
From CoplandSpec Require Import Attestation_Session.
From CVM Require Import IO_Utils Monad Impl.

Axiom do_remote_res_axiom : forall (cfg : CVM_Config) p e t res,
  do_remote (cc_session cfg) p e t = res ->
  forall st i,
    st = {| st_trace := nil; st_evid := i |} ->
    exists (cfg' : CVM_Config) st',
      build_cvm e t cfg' st = (res, st') /\
      session_plc (cc_session cfg') = p /\
      session_context (cc_session cfg') = session_context (cc_session cfg).
