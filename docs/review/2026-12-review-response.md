# CVM review, findings 1 and 2: the axioms and remote evidence

Dated 2026-12-24, updated 2026-12-29. Responds to findings 1 and 2 of the
review excerpted in `2026-12-review-excerpt.md` (made at commit `43e89fb`).

Status: finding 2 and the remote half of finding 1 are fixed by the change
this document accompanies (section 2.5). The parallel half of finding 1 is
analyzed here but not yet fixed. Experiments other than that change were run
on scratch copies.

## 1. Status of the two findings

Both hold.

| # | Sev. | Finding | Confirmed here by |
|---|------|---------|-------------------|
| 1 | High | Both axioms in `Cvm_Axioms.v` prove `False` | Rocq |
| 2 | Med | Remote evidence is accepted with whatever type it claims | run |

How the checks were done:

- **Rocq (finding 1).** The theories of the `feature/copland-provenance`
  branch were compiled in a scratch copy with Rocq 9.0.1 against the
  installed libraries. `Cvm_Axioms.v` is identical on that branch and on
  `main`. The reviewers' proof file compiled after adding one field
  (`nonce_args`) that the branch added to `GlobalContext`.
- **Run (finding 2).** Reproduced with a `cvm` binary built from unmodified
  `main` while testing the fix; see the table in section 2.5.

## 2. Finding 1 in detail

### 2.1 How the axioms prove `False`

Three independent contradictions, each accepted by Rocq:

| | Axiom | Why it is contradictory | What Rocq derives |
|---|---|---|---|
| A | `do_remote_res_axiom` | `sc'` is bound by `forall`, but the conclusion asserts `session_plc sc' = p`. Any session can be chosen for `sc'`. | `"b" = "a"` |
| B | `do_remote_res_axiom` | It equates the remote call's result with a local run, for every result. `do_remote` is a real definition (only `Opaque`): with an empty place map it returns an error, while `asp NULL` run locally succeeds. | `res ... = err (dispatch_error Unavailable)` |
| C | `parallel_vm_thread_axiom` | `parallel_vm_thread` does not take the session, yet its result is equated with `build_cvm` in every session at that place. Two sessions with different ASP callbacks disagree. | one value equal to two distinct errors |

With `False` available, Rocq also accepted "every run returns empty evidence",
"every run fails", "any evidence is well-formed" and `0 = 1`. So acceptance of
the four headline theorems is not, by itself, evidence that they hold.

`Print Assumptions` for the headline theorems:

| Theorem | Remote axiom | Parallel axiom | `JSON_canonical_stringification` |
|---|:---:|:---:|:---:|
| `cvm_deterministic_Evidence` | no | yes | yes |
| `cvm_preserves_wf_Evidence` | yes | yes | yes |
| `cvm_evidence_type` | yes | yes | yes |
| `cvm_trace_respects_events` | yes | yes | yes |

The last column is an axiom of the rocq-json library. The theorems reach it
only through the definition of `do_remote`, and it is outside the scope of
this document.

### 2.2 Do the existing proofs derive `False`?

No. The proof state was printed at each of the six places where an axiom is
applied, with the axioms unchanged.

**Remote axiom, three uses.** Automation instantiates the free `sc'` with the
caller's own session `sc`. The proof then holds two facts that are false in
general:

- the remote term ran in the caller's own session
  (`build_cvm ... t sc ... = (res ..., x)`), and
- the caller's place is the remote place (`session_plc sc = p`).

| Theorem (`att` case) | Unsound fact used |
|---|---|
| `cvm_evidence_type` | both |
| `cvm_preserves_wf_Evidence` | the local-session run only |
| `cvm_trace_respects_events` | both; the goal's events read `req ... p p ...` |

Each case then closes by the induction hypothesis on the local session. To
confirm this is not proof by contradiction, the goal was replaced with `False`
right after the axiom step at each site; the rest of the proof then fails in
all three.

**Parallel axiom, three uses.** Each proof applies the axiom once per thread
with the session set to the current one. That single instantiation is the
intended meaning and is what a correctly stated axiom would give. The
`False`-goal test was not run at these sites; this rests on the printed
states.

**Reading of the result.** The proofs are honest arguments from premises that
are too strong. The remote cases establish the theorems only under the
assumption that the remote place is the local place. The theorems remain
formally unestablished while the axioms are inconsistent, but the reasoning is
repairable.

### 2.3 Experiment already run: a sound remote axiom

The remote axiom was restated for successful results only, with the remote
session existential:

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

`Verification.v` then compiles with one added line in the `att` case of
`cvm_preserves_wf_Evidence`:

```coq
    rewrite <- Hand_r0 in *; eapply IHt; eauto.
```

This matches the reviewers' experiment.

### 2.4 Experiment: a sound parallel axiom

The reviewers did not attempt this one. The stub was given the session as an
argument and the axiom restated for that session:

```coq
(* IO_Axioms.v *)
Definition parallel_vm_thread (sc : Session_Config) (l:Loc) (p:Plc)
    (e:Evidence) (t: Term) : Result Evidence CVM_Error. Admitted.

(* Monad.v *)
Definition do_wait_par_thread (loc:Loc) (p:Plc) (e:Evidence) (t: Term)
    : CVM Evidence :=
  sc <- get_config ;;cvm
  match (parallel_vm_thread sc loc p e t) with
  | res e' => CVM_ret e'
  | err s => CVM_fail s
  end.

(* Cvm_Axioms.v *)
Axiom parallel_vm_thread_axiom : forall sc i t e p res,
  parallel_vm_thread sc i p e t = res ->
  forall st,
    st = {| st_trace := nil; st_evid := i |} ->
    session_plc sc = p ->
    exists st', build_cvm e t sc st = (res, st').
```

Results, checked by Rocq 9.0.1 on a scratch copy of the branch's theories:

- **`Verification.v` compiles with one mechanical change and no proof
  changes.** The only edit is one extra `_` in the pattern at line 300 that
  matches the stub's (now five) arguments. All three `bpar` proof steps go
  through as written. This agrees with section 2.2: the proofs only ever used
  the axiom at the current session.
- **Contradiction C no longer goes through.** Replayed against the restated
  axiom, the two sessions give equations about two different calls
  (`parallel_vm_thread sc0 ...` and `parallel_vm_thread sc1 ...`), and
  `congruence` fails.
- **Both restatements together.** With the remote axiom of section 2.3 and
  this parallel axiom, `Verification.v` compiles with two changed lines in
  total: the pattern above and the one added line in
  `cvm_preserves_wf_Evidence`. Contradiction B's premise is no longer
  provable, and contradiction A can no longer be stated.

Limits of this result:

- **Not finding a contradiction is not a consistency proof.** The argument
  that the restated parallel axiom is consistent is informal: a stub defined
  as "run `build_cvm` in the given session from a fresh state" satisfies it,
  and that definition is well-founded because `build_cvm` only calls the stub
  on a subterm. This was not mechanized.
- **The restated axiom is still false of the shipped stub**, which always
  returns an error because `bpar` is not implemented on `main`. It is a
  specification for a real implementation, not a description of `main`
  today.
- **The four theorems still depend on `JSON_canonical_stringification`**,
  the rocq-json axiom noted in 2.1, which these restatements do not touch.
- The CakeML stub in `IO_Axioms.cml` needs the same extra argument. That side
  was not built.

### 2.5 Agreed design for the remote case: compute the type, check the count

Decided 2026-12-29, after working through alternatives (a restated axiom, a
per-place "conformance" hypothesis, and checks on received evidence).

**The design.** The caller does not accept an evidence type from the peer.
In `do_remote`:

1. Compute the expected type with
   `eval (session_context sc) q (get_et e) t` before dispatching. If the term
   does not type, fail before anything is sent.
2. Compute the expected count with `et_size` of that type.
3. Send the request and take only the raw values from the reply.
4. Fail unless the number of raw values equals the expected count.
5. Return `evc rawev expected_type`.

This mirrors what `bundle_asp` already does for ASP results, where the ASP
returns raw values only and the CVM attaches the type.

**Effect on the axioms.** The remote axiom is removed, not restated. In its
place is a lemma proved from the definition of `do_remote`:

```coq
Lemma do_remote_spec : forall sc q e t e',
  do_remote sc q e t = res e' ->
  eval (session_context sc) q (get_et e) t = res (get_et e') /\
  wf_Evidence (session_context sc) e'.
```

The trusted surface for remote calls becomes `make_network_request` alone, an
admitted function with no assumptions attached, so the theorems hold for any
behavior of the network or the peer.

| Concern | Before | After |
|---|---|---|
| Remote evidence type | assumed (inconsistent axiom) | by construction |
| Remote evidence well-formed | assumed | checked at run time |
| Remote `rpy` trace entry | assumed | by construction |
| What remote evidence means | not stated | not stated |

**Why this over the alternatives.**

- It establishes exactly the two facts the `att` proof cases consume, and
  claims nothing else.
- It cannot be inconsistent, because there is no assumption to misstate.
- It leaves no existential or free variable for automation to instantiate,
  which is how the false theorems in `axiom-false-theorem-example.md`
  were proved.
- It also closes finding 2 at run time.

**What it does not establish.**

- That the raw values are what an execution at `q` would produce. That is the
  job of signatures and appraisal in the protocol.
- That the remote events in the caller's trace occurred. Those entries are
  computed locally by `events_fix` from the term; only the `rpy` entry depends
  on the reply, through its type. `cvm_trace_respects_events` therefore says
  the caller's record matches the specification, not that the events happened
  at `q`.

**Alternatives considered and set aside.**

- *Restated remote axiom (2.3).* Sound as far as tested, but still an
  assumption about every peer, and unnecessary once the caller checks.
- *A per-place conformance hypothesis* ("every successful reply from `q` is a
  value `build_cvm` would return under some configuration at `q`"). Not needed
  by any current theorem. In the present model, with ASPs and the network as
  pure functions, it is a predicate on the returned value and cannot express
  that the peer actually ran anything; it adds little beyond the checks. To be
  revisited only when a theorem about the meaning of remote evidence needs it.
- *Discharging conformance by checks on evidence.* Infeasible today: the model
  has no signature semantics, no adversary, and a single global filesystem
  function. With those added, checks would reduce conformance to cryptographic
  and root-of-trust assumptions, not remove it.

**Prototype result (2026-12-29).** Implemented in a scratch copy of the
`feature/copland-provenance` theories (commit `7cc62e8`) and compiled with
Rocq 9.0.1.

| File | Change |
|---|---|
| `Monad.v` | `do_remote` computes the type and size before dispatch, checks the reply's count, rejects a claimed type that differs, and returns the evidence with the computed type. New lemma `do_remote_spec`, proved in four lines. |
| `Cvm_Axioms.v` | `do_remote_res_axiom` deleted. |
| `Verification.v` | The three `att` cases now apply `do_remote_spec`. Each became one line; 12 lines changed in total, with a net reduction of six. |

- All theories except `FrontEnd.v` compile. `FrontEnd.v` performs the CakeML
  extraction and was not run in the scratch copy.
- `Print Assumptions` for the four headline theorems no longer lists
  `do_remote_res_axiom`. Remaining: `parallel_vm_thread_axiom`, the admitted
  `parallel_vm_thread`, `make_network_request` and `JSON_from_string`, and
  `JSON_canonical_stringification`.
- The three false theorems from `axiom-false-theorem-example.md` were
  retried with the same automation against `do_remote_spec`; none goes
  through.
- The place-map lookup still comes first, so an unknown place reports
  `Unavailable` as before. Typing failures are now reported before the
  request is sent.
- The wire format is unchanged. The peer's claimed type is still parsed and
  is compared with the computed one using the existing decidable equality on
  `EvidenceT`.

**On `main` (2026-12-29).** The same change applies unmodified to `main`
(`43e89fb`) and is what branch `fix/remote-evidence-check` contains.

- *Build.* The development machine's opam switch pins `rocq-copland-spec`
  and `rocq-copland-manifest-tools` to feature checkouts, against which
  unmodified `main` does not build. The `main` versions of both libraries
  were built separately and the branch compiled against those with
  `rocq compile`. All theories compile, `FrontEnd.v` extracts, and `bake`
  links a `cvm` binary.
- *Run.* The fixed binary and an unpatched `origin/main` binary were run
  against a local ZeroMQ peer that executes an unpatched CVM and optionally
  tampers with its reply. Terms: `att P1 meas` and `lseq (att P1 meas) APPR`.

| Peer reply | Unpatched `main` | Fixed |
|---|---|---|
| Unmodified | accepted | accepted, identical output |
| Empty raw values with type `mt_evt` (the finding 2 exploit) | accepted; the following `APPR` runs 0 appraisal ASPs | rejected: wrong number of raw values |
| One extra raw value | accepted | rejected: wrong number of raw values |
| Right count, place changed in the claimed type | accepted | rejected: claimed type differs |

  Rejections are reported as errors on stderr.

Not verified: a `dune build` of the branch against released packages (CI
would do this), and interoperation with peers other than a `main` CVM.

**Parallel case.** Not part of this decision. The same compute-and-check
approach would cover the evidence-type and well-formedness theorems for a
child process's result. Determinism would still need an assumption, because
the two runs being compared call the stub with different starting event IDs.

### 2.6 Proposed fix

1. **Remote axiom.** Done: removed, as described in 2.5.
2. **Parallel axiom.** Adopt the restatement in 2.4: three small source
   changes (`IO_Axioms.v`, `do_wait_par_thread` in `Monad.v`, the axiom), one
   pattern in `Verification.v`, and the matching argument in
   `IO_Axioms.cml`. Alternatively drop the axiom on `main` while `bpar` is
   unimplemented.
3. **Guard against regressions.** Add `Print Assumptions` for the four
   theorems to the build, so the trusted base is visible and a new axiom is
   noticed.

Proof impact of item 2 as tested: one changed line in `Verification.v`.

Open point: `feature/bpar-parallel-subprocess` already rewrites
`Cvm_Axioms.v`. It makes the remote session existential, which removes
contradiction A. From reading only (not checked in Rocq):

- its remote axiom still covers error results, so contradiction B should
  still apply;
- its new `collect_par_subprocess_axiom` has the same shape as the old
  parallel axiom, so contradiction C should still apply.

## 3. Decisions

### D1. How to repair the remote axiom (finding 1)

- Options were: restate the axiom (section 2.3); or have the caller compute
  the type and check the count, and drop the axiom.
- **Decided 2026-12-29:** the second. See section 2.5.

### D2. `bpar` on `main` (finding 1)

- If `feature/bpar-parallel-subprocess` is merging soon, fix the parallel
  axiom there and skip the `main`-only workarounds. Otherwise reject `bpar` up
  front on `main` and drop the parallel axiom.

## 4. Not yet done

- Only the remote fix of section 2.5 has been written.
- Consistency of the restated axioms rests on an informal argument, not a
  mechanized model.
- The restated parallel stub was not carried through to `IO_Axioms.cml` or a
  built binary.
- The bpar branch's axioms have been read, not checked in Rocq.
- The proofs in `Verification.v` were examined only at the six axiom
  applications; they were not audited step by step.

The scratch copies and probe files used for sections 2.1 to 2.4 were not
kept. `axiom-false-theorem-example.md` gives steps to rebuild one.
