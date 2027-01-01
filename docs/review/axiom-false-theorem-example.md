# CVM axioms: proving a false theorem by accident

Date: 2026-12-29. Companion to `2026-12-review-response.md`, finding 1 ("Both
axioms in `Cvm_Axioms.v` prove `False`").

This shows what the inconsistency allowed in practice: a false theorem that
Rocq accepted at commit `43e89fb`, proved with the project's usual automation
and without anyone writing a proof by contradiction. The axiom it relies on,
`do_remote_res_axiom`, is removed by the change this document accompanies.

Everything here was compiled with Rocq 9.0.1 in a scratch copy of the
`feature/copland-provenance` theories (commit `7cc62e8`), whose
`Cvm_Axioms.v` is identical to `origin/main`. Nothing was added to the
repository.

## 1. The theorem

Suppose someone wants a lemma about asking two different places to run the
same term. They add the reasonable precondition `q1 <> q2` and, by mistake,
state a conclusion that is far too strong:

```coq
From RocqCandy Require Import All.
From CoplandSpec Require Import Term_Defs Event_System Attestation_Session.
From CVM Require Import Impl St Monad Cvm_Axioms Verification.

(* "Evidence gathered from two distinct places is always empty." *)
Theorem distinct_places_give_empty_evidence :
  forall t q1 q2 e sc st e1 e2 st1 st2,
    q1 <> q2 ->
    build_cvm e (att q1 t) sc st = (res e1, st1) ->
    build_cvm e (att q2 t) sc st = (res e2, st2) ->
    e1 = mt_evc /\ e2 = mt_evc.
Proof.
  intros; simpl in *; cvm_monad_unfold; ff;
  repeat (find_eapply_lem_hyp do_remote_res_axiom; ff).
  Unshelve. all: first [ eapply 0 | assumption ].
Qed.
```

The statement says remote attestation never returns anything, which is
absurd. Rocq accepts it.

The proof script is the idiom `Verification.v` already uses in its `att`
cases (for example line 728): unfold, apply the remote axiom, call `ff`. It
contains no `exfalso`, `contradiction` or `discriminate`.

## 2. How the automation gets there

The axiom being applied:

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

`sc'` is bound by `forall`, so applying the axiom leaves it as an unresolved
placeholder `?sc'`.

Proof state after the first axiom step and `ff`:

```
H       : q1 = q2 -> False
Hand_l0 : session_plc sc = q2
|- e1 = mt_evc
```

Proof state after the second axiom step, before `ff` runs again:

```
H       : q1 = q2 -> False
Hand_l0 : session_plc sc = q2
Heq3    : exists st', ... /\ session_plc ?sc' = q1 /\ ...
|- e1 = mt_evc
```

What `ff` then does, unprompted:

1. It fills the placeholder `?sc'` with the only session in scope, `sc`.
2. That has now happened once per remote call, giving `session_plc sc = q2`
   and `session_plc sc = q1`.
3. It rewrites one into the other, obtains `q1 = q2`, and closes the goal
   against `H`.

The goal `e1 = mt_evc` is never examined. Any conclusion would have been
"proved" the same way. The author sees a short, familiar-looking script end
in `Qed`.

## 3. Two milder examples: too strong, no contradiction needed

These also compile today with the same tactics.

```coq
(* "Asking two places to run the same term yields the same evidence." *)
Theorem remote_evidence_place_irrelevant :
  forall t q1 q2 e sc st e1 e2 st1 st2,
    build_cvm e (att q1 t) sc st = (res e1, st1) ->
    build_cvm e (att q2 t) sc st = (res e2, st2) ->
    e1 = e2.
Proof.
  intros; simpl in *; cvm_monad_unfold; ff;
  repeat (find_eapply_lem_hyp do_remote_res_axiom; ff);
  eapply cvm_deterministic_Evidence; eauto.
  Unshelve. all: first [ eapply 0 | assumption ].
Qed.

(* "A CVM only ever dispatches to its own place." *)
Theorem remote_target_is_self : forall t q e sc st e' st',
  build_cvm e (att q t) sc st = (res e', st') ->
  session_plc sc = q.
Proof.
  intros; simpl in *; cvm_monad_unfold; ff;
  find_eapply_lem_hyp do_remote_res_axiom; ff.
  Unshelve. all: first [ eapply 0 | assumption ].
Qed.
```

- **`remote_evidence_place_irrelevant`** follows because the axiom says both
  remote runs equal a local run in `sc`, after which
  `cvm_deterministic_Evidence` finishes it. For attestation this is a
  damaging claim: a compromised place would return the same evidence as an
  honest one.
- **`remote_target_is_self`** is the axiom's unsound conjunct read off
  directly.

## 4. Under the restated axioms

The same three scripts were compiled against a scratch copy in which both
axioms are restated as proposed in `2026-12-review-response.md`, sections 2.3
and 2.4.

| Theorem | Current axioms | Restated axioms |
|---|---|---|
| `distinct_places_give_empty_evidence` | proved | script fails |
| `remote_evidence_place_irrelevant` | proved | script fails |
| `remote_target_is_self` | proved | script fails |

The same holds for the fix that was adopted, in which the remote axiom is
removed and the proofs use the lemma `do_remote_spec`: retried against that
lemma, none of the three scripts goes through.

A failing script shows the shortcut is gone. It is not a proof that the
statements are false: the network and the peers are abstract in the model, so
their negations are not provable either.

## 5. What this shows

- The inconsistency does not need to be exploited on purpose. Ordinary
  automation, used the way the project already uses it, can close a false
  goal.
- A short proof that ends in `Qed` gives no warning. `Print Assumptions` on
  the result lists `do_remote_res_axiom`, which is the only visible sign.
- The existing headline proofs do not take this shortcut (see section 2.2 of
  `2026-12-review-response.md`), but nothing prevented a new lemma from doing
  so while the axiom stood.

## 6. Reproducing

The scratch copies were not kept. To reproduce, starting from a commit that
still has `do_remote_res_axiom` (`43e89fb` or earlier):

1. Export the theories to an empty directory:
   `git archive HEAD theories | tar -x -C <dir>`.
2. Compile `St`, `IO_Axioms`, `IO_Utils`, `Monad`, `Impl`, `Cvm_Axioms` and
   `Verification` in that order with `rocq compile -R . CVM <file>.v`
   (`Verification.v` takes about 40 seconds).
3. Save the theorems above, with the three `From ... Require` lines, as a
   `.v` file and compile it with `rocq compile -R <dir>/theories CVM <file>.v`.
