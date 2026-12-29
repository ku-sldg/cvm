# Review of ~/cvm (excerpt)

> Excerpt of an external review, limited to findings 1 and 2. Passages
> omitted from the original are marked `[...]`. Nothing else is altered.

Reviewed at commit 43e89fbda81d (2026-12-22). Scope: everything except
`stubs/FFI`, which was reviewed separately in `~/cvm-ffi.md`. That is the Rocq
theories (`theories/*.v`), the CakeML stubs outside `FFI`
(`stubs/{IO_Axioms,JSON_Axioms,CakeML_Json,Parser,ByteString}.cml`) and the
build and packaging files. Dependencies were read only where this code relies
on them.

## Summary

The most important result concerns the proofs, not the binary: both axioms in
`theories/Cvm_Axioms.v` are inconsistent, so the theorems that use them are
formally empty. [...]

| # | Severity | Finding | Verified |
|---|----------|---------|----------|
| 1 | High | Both axioms in `Cvm_Axioms.v` prove `False` | Rocq |
| 2 | Medium | Evidence from a remote place is accepted with whatever type it claims | run |
| [...] | | | |

"Verified" says how the finding was confirmed: "Rocq" means a proof checked by
Rocq 9.0.1, "run" means reproduced with the built `cvm` binary or with the stub
compiled by CakeML, "reading" means source inspection only.

Context for the severities, as in the FFI review: `cvm` is a one-shot CLI. The
request supplies the term, the initial evidence and the whole attestation
session (the CVM's own place name, the place-to-address map, the ASP type
signatures and the appraisal duals). The manifest, given on the command line,
contributes only the set of runnable ASPs, their file names and a policy.

## How this was checked

No Rocq or CakeML toolchain is installed on this machine and Docker is not
usable from this account, so a private one was built under the session's
scratch directory: opam 2.6.1, OCaml 5.3.0, Rocq 9.0.1, dune 3.23.1, and from
the ku-sldg opam repository rocq-candy 0.6.0, rocq-json 0.6.0,
rocq-copland-spec 0.6.0, rocq-copland-manifest-tools 0.6.0,
rocq-EasyBakeCakeML 0.6.0, rocq-logging 0.1.2, rocq-cli-tools 0.2.0 and
bake 1.4.0 (which brings the CakeML compiler). The repository was cloned to the
scratch directory and built there; nothing in `~/cvm` was changed.

`zeromq-devel` is not installed, so the build used a hand-written `zmq.h`
declaring the functions `socket_ffi.c` calls and a matching `libzmq.pc` that
links the real `/usr/lib64/libzmq.so.5`.

- Proofs: `dune build` compiles all theories without proof errors. A separate
  file (reproduced under finding 1) derives `False` from each axiom and prints
  the assumptions of the four headline theorems.
- Binary: the resulting `cvm` was run against shell-script ASPs and a small
  ZeroMQ REP peer written for the purpose.
- [...]

Not done: no fixes were written, apart from one experiment described under
finding 1. The proofs in `Verification.v` were not audited step by step; what
was checked is that they compile and what they assume. The dependencies were
not reviewed as such. Nothing was tested on arm64 or with a real multi-host
deployment.

The scratch directory
(`/tmp/claude-1000/s/923066983968/scratchpad`) does not survive a reboot.

## Findings

### 1. Both axioms in `Cvm_Axioms.v` prove `False` (High)

`theories/Cvm_Axioms.v:5-22`; used at `theories/Verification.v:301, 728, 746,
991, 1000, 1154`

**`do_remote_res_axiom`** (lines 12-22):

```coq
Axiom do_remote_res_axiom : forall sc p e t res,
  do_remote sc p e t = res ->
  forall st sc' i,
    st = {| st_trace := nil; st_evid := i |} ->
    exists st',
      build_cvm e t sc st = (res, st') /\
      session_plc sc' = p /\
      session_context sc' = session_context sc.
```

- `sc'` is bound by `forall`, yet the conclusion states `session_plc sc' = p`.
  Every session would have place `p`. Two sessions with different places give
  `False`.
- `build_cvm e t sc st` runs the term in the caller's session `sc`, not in the
  remote one. The comment in the axiom says as much. The proofs of the `att`
  cases depend on this: they instantiate `sc'` with `sc` and so obtain "my
  place is the remote place".
- `do_remote` is an ordinary definition (`Opaque` only hides it from tactics),
  and the axiom contradicts it. With an empty place map `do_remote` returns
  `err (dispatch_error Unavailable)`, while `build_cvm` of `asp NULL` returns
  `res mt_evc`.

**`parallel_vm_thread_axiom`** (lines 5-10): `parallel_vm_thread` takes a
location, a place, evidence and a term, but not the session. The axiom equates
its result with `build_cvm` in every session whose place is `p`. Two such
sessions with different ASP callbacks give different results for `asp SIG`,
hence `False`. The realization in `stubs/IO_Axioms.cml:73-81` always returns an
error, so the axiom is also false of the shipped code.

Both were checked by Rocq. The file, compiled with
`rocq compile -R <cvm>/_build/default/theories CVM AxiomCheck.v`:

```coq
From RocqCandy Require Import All.
From RocqJSON Require Import JSON JSON_Axioms JSON_Stringification.
From CoplandSpec Require Import Term_Defs Attestation_Session.
From CVM Require Import Impl St Monad IO_Utils Cvm_Axioms Verification.
Set Default Proof Mode "Classic".
Local Open Scope string_scope.

Definition G0 : GlobalContext := {| asp_types := []; asp_comps := [] |}.
Definition mk_sc (p : Plc) (cb : ASPCallback DispatcherErrors) : Session_Config :=
  {| session_plc := p; session_context := G0; asp_cb := cb;
     plc_map := []; pubkey_map := []; policy := [] |}.
Definition cb0 : ASPCallback DispatcherErrors := fun _ _ => err Unavailable.
Definition cb1 : ASPCallback DispatcherErrors := fun _ _ => err (Runtime "x").

Theorem do_remote_res_axiom_proves_False : False.
Proof.
  destruct (do_remote_res_axiom (mk_sc "a" cb0) "a" mt_evc (asp NULL) _ eq_refl
              (mk_st nil 0) (mk_sc "b" cb0) 0 eq_refl) as [st' [_ [H _]]].
  cbv in H. discriminate H.
Qed.

Theorem do_remote_res_axiom_contradicts_do_remote : False.
Proof.
  destruct (do_remote_res_axiom (mk_sc "a" cb0) "b" mt_evc (asp NULL) _ eq_refl
              (mk_st nil 0) (mk_sc "a" cb0) 0 eq_refl) as [st' [H _]].
  Transparent do_remote.
  cbv in H. discriminate H.
Qed.

Theorem parallel_vm_thread_axiom_proves_False : False.
Proof.
  destruct (parallel_vm_thread_axiom 0 (asp SIG) mt_evc "a" _ eq_refl
              (mk_st nil 0) (mk_sc "a" cb0) eq_refl eq_refl) as [s1 H1].
  destruct (parallel_vm_thread_axiom 0 (asp SIG) mt_evc "a" _ eq_refl
              (mk_st nil 0) (mk_sc "a" cb1) eq_refl eq_refl) as [s2 H2].
  cbv in H1, H2. congruence.
Qed.
```

`Print Assumptions` on the theorems listed at the top of `Verification.v`:

| Theorem | `do_remote_res_axiom` | `parallel_vm_thread_axiom` |
|---------|:---:|:---:|
| `cvm_deterministic_Evidence` | no | yes |
| `cvm_preserves_wf_Evidence` | yes | yes |
| `cvm_evidence_type` | yes | yes |
| `cvm_trace_respects_events` | yes | yes |

So all four rest on an inconsistent axiom. The cases for `asp`, `lseq` and
`bseq` do not use the axioms and are presumably sound, but that is not what
the theorem statements claim.

Experiment: the remote axiom was restated as its comment intends, for
successful results and with the remote session existentially quantified:

```coq
Axiom do_remote_res_axiom : forall sc p e t e',
  do_remote sc p e t = res e' ->
  forall st i,
    st = {| st_trace := nil; st_evid := i |} ->
    exists sc' st',
      build_cvm e t sc' st = (res e', st') /\
      session_plc sc' = p /\
      session_context sc' = session_context sc.
```

With that, `Verification.v` compiles after one added line in
`cvm_preserves_wf_Evidence` (after line 991:
`rewrite <- Hand_r0 in *; eapply IHt; eauto.`). So the remote half of the
theorems survives the correction. The parallel axiom was not attempted: a
sound version needs `parallel_vm_thread` to receive the session, which changes
its signature and the stub.

Suggestions:

- State both axioms for successful results only, and make the remote session
  existential.
- Give `parallel_vm_thread` the session, or drop the axiom while `bpar` is
  unimplemented (finding 7).
- Better than assuming the remote is honest: check the returned evidence at
  run time (finding 2). The evidence-type and well-formedness theorems for
  `att` then need no axiom.
- Add `Print Assumptions` for the headline theorems to the build, so the
  trusted base is visible.

### 2. Evidence from a remote place is accepted with whatever type it claims (Medium)

`theories/Monad.v:360-386, 400-411`

A `ProtocolRunResponse` carries `Evidence`, which is raw values plus their
evidence type. `do_remote` returns it as received when `SUCCESS` is true. The
CVM does not compare the type with what the term must produce, nor the number
of raw values with the size of the type. Everything needed for the check is
local: `eval (session_context sc) q (get_et e) t` gives the expected type.

Later steps then act on the remote's claim. `invoke_APPR` walks the evidence
type to decide which appraisal ASPs to run, and for `mt_evt` it runs none
(`Monad.v:212`).

Reproduced with a peer that answers every request with empty evidence of type
`mt_evt`:

```
term: att P1 (SIG)
  -> SUCCESS true, PAYLOAD [{RawEv: []}, mt_evt]
term: lseq (att P1 (SIG)) (APPR)
  -> SUCCESS true, PAYLOAD [{RawEv: []}, mt_evt]     appraisal ASPs run: 0
```

For comparison, a local `SIG` followed by `APPR` runs the appraisal ASP and
returns a `split_evt` type that records it.

A relying party that checks the type of the final evidence against the term
would notice. Nothing in this repository does, and the appraisal step in the
middle is skipped without any error.

Fix: in `remote_session`, compute the expected type, require `get_et e'` to be
equal to it and `length (get_bits e')` to match `et_size`, and fail otherwise.
This is the run-time fact that `do_remote_res_axiom` assumes.

[...] Findings 3 to 15 and the follow-ups to the FFI review are omitted from
this excerpt.
