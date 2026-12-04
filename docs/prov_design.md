# `PROV`: a Copland primitive for execution provenance

**Status: design, 2026-12-04. No code yet.** Branch `feature/copland-provenance`,
cut at `6b19dfe`, before the side-car work (`feature/sidecar-self-cert`,
PR #14), which this design replaces as the principled form of the same
goal. Decisions below were taken in discussion on 2026-12-04; open points
are marked.

## 1. Goal

Let a Copland phrase state, as evidence, who executed it: the CVM binary,
the inputs that CVM was given, and the ASP binaries that produced each piece
of evidence, measured before they ran. The verifier should be able to
appraise this with the CVM, by the same `APPR` machinery it uses for
everything else, and the construct should be explainable in one sentence of
the Copland specification.

The side-car work reached most of this through two new request actions
outside the language. `PROV` puts it inside the language, beside `!`
(`SIG`), `#` (`HSH`) and `?` (`APPR`).

## 2. The primitive in one sentence

`PROV` certifies the execution of the evidence so far: the CVM that produced
it, the inputs that CVM was given, and, for every own-place ASP event in the
evidence, the binary dispatched for that event in this run, measured when it
was dispatched.

It is a constructor of `ASP`, interpreted by the evaluator like `APPR`, not
dispatched to one external ASP. Its position in a phrase is a step:

```
t -> PROV -> !            certify what produced t's evidence, then sign both
PROV -> t -> PROV -> !    executor and inputs before anything ran, producers after
@q[ t -> PROV ]           q certifies its own producers, where it ran
```

### 2.1 Decisions taken

1. **One primitive.** The CVM is the one producer present in every event
   and its inputs determine how every event was resolved, typed and
   bundled, so executor identity, inputs and per-producer digests are one
   notion of provenance. A separate executor primitive was considered and
   rejected (2026-12-04).
2. **Inputs include the term.** The request term is an input to the CVM; its
   digest is emitted beside the session's and the manifest's. It travels to
   the evaluator in `CVM_Config`, as the manifest already does.
3. **Measure at dispatch, emit at `PROV`.** Binary digests are taken by the
   dispatcher immediately before each ASP executes and recorded in a
   per-run log; `PROV` reports the log. A postfix `PROV` that hashed
   binaries when it ran would attest files after their use.
4. **Slot list from the type, slot values from the log.** The type system
   must know how many slots `PROV` emits, so the list of producer slots is
   a function of the evidence type. What each slot holds comes from the
   log. Where the two disagree, the slot carries a distinguished
   *not-dispatched-in-this-run* mark (section 5).
5. **Glyph: open.** `?` is appraisal; `!`, `#`, `_`, `{}`, `*`, `@`, `->`,
   `-<-`, `-~-`, `<<>>`, `%`, `,` are taken. Candidates only were requested
   on 2026-12-02; none chosen.

## 3. What one `PROV` emits

A fixed prefix, then one slot per own-place producer event, then the type
digest. Outermost first in RawEv (the CVM prepends), so execution order is
the reverse:

| group | slots | source |
|---|---|---|
| executor | `self` (sha256 of the running CVM executable), `version` | evaluator, via FFI / constant |
| inputs | `manifest`, `session`, `term` — sha256 of the CVM's canonical printing of each parsed input | evaluator, canonical printer + sha256 axiom |
| producers | one per own-place `asp_evt` in the evidence type, in execution order: the dispatch-time sha256 of the binary that produced it, or the not-dispatched mark | the dispatch log |
| binding | `type` — sha256 of the canonical printing of the evidence type walked | evaluator |

Every slot is base64 of raw bytes, the asp-libs RawEv convention, so
`goldenbytes_appr`-style duals judge them unchanged. Each slot is its own
`asp_evt` with a built-in ASP id and arguments that say what it measured
(`{"asp": "<id>"}` for a producer, `{"input": "manifest"}` for an input),
so expectations are keyed by ASP id and input name, never by file path, and
transfer across installations.

Built-in ids (working names): `prov:self`, `prov:version`, `prov:input`,
`prov:asp`, `prov:type`. Each is typed `EXTEND 1`, `EvInSig NONE`, in a
built-in context fragment every session gets; a session may repeat the
entries verbatim and may not retype them (the side-car's conflict rule,
kept). Their dual is a golden comparison.

## 4. Semantics in copland-spec

- `ASP` gains `PROV`.
- `prov_procedure G p (log) et : EvidenceT` builds the chain of
  section 3's events over `et`. The producer list is
  `own_place_events p et`: the `asp_evt` nodes with place `p` whose ASP id is
  not a built-in, in execution order (left before right under `split_evt`,
  inner before outer under `asp_evt`). The log is abstract here; the
  procedure's *shape* depends only on `et`, so `et_size`, `events_size` and
  typing need no log.
- `eval G p et (asp PROV) = prov_procedure G p _ et`;
  `events` emit one `umeas` per built-in event with its params;
  `et_size` adds `5 + |own_place_events p et| + 1`.
- Appraisal: `appr_procedure` already handles `asp_evt` with a dual in
  `asp_comps`; the built-in fragment supplies the duals.
- Two abstract functions, realised by the CVM: `term_digest : Term -> BS`
  and `evidence_type_digest : EvidenceT -> BS`, both "sha256 of the
  canonical printing". The printer is Rocq (`to_JSON` then `JSON_to_string`
  with object keys sorted, including inside `ASP_ARGS`); the hash is an
  `Admitted` definition like `make_fs_request`. The printer being extracted
  Rocq code means copland-evidence-tools can ship a `digest` command from the
  same source, so appraisers never reimplement it.

Caveat carried from the side-car work: the JSON decoder for constructor
objects is sensitive to key order (a sorted-key term fails to parse). The
printer sorts only for digesting; what the CVM accepts on input is a
separate robustness item.

## 5. The dispatch log, and the corner cases it settles

**The log.** Every `do_asp` appends `(params, digest)` before executing the
ASP: resolve the path exactly as the dispatcher resolves it (`ASP_Mapping`,
else `asp_bin/<id>`), read the file, sha256 it, then execute. One entry per
dispatch, never cached across dispatches of the same id, so a swap between
two invocations is visible.

**Where it lives.** Two choices, decision open but with a recommendation:

- *In the monad state* (`cvm_st` gains a log field; `do_asp` appends;
  `invoke_PROV` reads). Then the completeness property is a theorem (section
  7). Every lemma in `Verification.v` destructs `cvm_st`, so the field
  touches all of them, as the `CVM_Config` refactor for `bpar` did.
  **Recommended.**
- *Below the boundary* (a table in the dispatcher stub). No proof changes;
  the property becomes an axiom on the callback, true by inspection.

**Pairing slots with entries.** The k-th own-place occurrence of `params` in
the type walk takes the k-th log entry for `params`. Where no entry exists,
the slot is the not-dispatched mark.

| case | what the type shows | what `PROV` emits | why it is right |
|---|---|---|---|
| evidence received as input (an appraisal run over a measurement package) | own-place events this run never dispatched | the mark | measuring them now would be post hoc; the measurement's own `PROV`, if any, travels in the evidence |
| `@p[t]` where `p` is this place | events with our place id from another process | the mark | not in our log; a type walk alone would misattribute them |
| `bpar` right branch | events dispatched by the subprocess CVM | their dispatch digests | **requires** the subprocess bundle to return the child's log and `collect_par_subprocess` to merge it; a child response without a log is rejected, never filled with marks |
| the same ASP twice | two occurrences | two entries, possibly different | one slot per occurrence, one entry per dispatch |
| an earlier `PROV`'s events | built-in ids | excluded from the producer list | their producer is the CVM, already `self` |
| `REPLACE` ASPs, appraisal duals | the input type kept beneath | earlier producers still listed | the type retains structure even when bits are replaced |
| `bseq left_path` / `right_path` | both branches in the join | both branches' producers | nothing that ran leaves the type |
| caller-forged initial type | fake own-place events | the mark, and the type digest binds the claim | sound; acceptability is the appraiser's call |
| `@q[t]` without a `PROV` inside | nothing about `q`'s binaries | nothing | phrase-level completeness; for negotiation and appraiser requirements |
| `PROV` first, empty evidence | no producers | executor, inputs, `type` of `mt_evt` | the before-view of `PROV -> t -> PROV` |

## 6. Changes in the CVM

- `St.v`: `CVM_Config` gains `cc_term : Term` (the request term, for the
  input digest); `cvm_st` gains the dispatch log (if the monad option is
  taken).
- `Monad.v`: `do_asp` records the dispatch digest; `invoke_PROV` folds
  `invoke_ASP` over the built-in events in section 3's order, the way
  `invoke_APPR'` folds over duals but without recursion into nested types;
  `do_prim e PROV = invoke_PROV e`.
- `Session_Config_Compiler.v`: the dispatcher serves `prov:*` ids inline
  (the side-car's dispatcher arm, reduced to `self`, `version`, input
  digests, the per-ASP digest from the log, and the type digest handed over
  in params); merges the built-in fragment; rejects a session that retypes
  a built-in.
- `IO_Axioms.v` / stubs: sha256 over a file and over a string, the self
  executable path — all exist on the side-car branch (`stubs/FFI/sha256.c`,
  `hash_ffi.c`, `HashFFI.cml`) and port unchanged.
- `bpar`: the subprocess bundle and response carry the child's log.
- No new request action, no new response shape: a `RUN` whose term contains
  `PROV` returns an ordinary `ProtocolRunResponse`.

## 7. Proofs

`Verification.v`'s four theorems gain a `PROV` case each: determinism,
`cvm_evidence_type` (the output type is `prov_procedure` over the input
type), `cvm_spans`, and `cvm_trace_respects_events`. `invoke_PROV` is a fold
over a list, so each case is an induction on that list; expected volume is
well under half of `APPR`'s lemmas.

With the log in the monad, one new theorem states the completeness
guarantee: for every `umeas` event at this place in the trace before a
`PROV`, `PROV`'s output has a producer slot for it holding the digest
recorded at that event's dispatch. With the log below the boundary the same
sentence is an axiom.

## 8. Tooling

`ASP` enum in rust-am-lib (serde), the `.cop` grammar in vs-copland, the
term builders in cvm-mcp, pybb's `copland.py` and `provision.py`
(`_measurement_term` strips `APPR`; it must leave `PROV`), and the docs.
pybb's ledger then needs a reader for `PROV` events in place of the
side-car's `CERT` view, and its appraisal injects expectations by ASP id and
input name — the cert-bundle and blessing machinery of ledger plan section T
carries over with `SELFCERT` replaced by a `PROV`-only run.

## 9. What carries over from the side-car branch

The vendored SHA-256 and its FFI, the dispatcher's path resolution shared
with measurement, the canonical printer's key sorting, the built-in typing
fragment and its conflict rule, and the finding about the key-order
sensitive decoder. The two request actions and the `CertifiedRunResponse`
record do not.

## 10. Limits

- Digest-then-execute by path leaves a window of microseconds; executing
  the hashed bytes closes it on Linux (`fexecve`) and not on macOS. A
  dispatcher property.
- Shared libraries an ASP loads, and files it reads at run time, are not
  measured.
- `session` and `term` digests carry absolute paths and compare only
  within an installation; `self`, `version` and producer digests compare
  across installations.
- Digests are of the CVM's canonical printing; a different CVM release may
  print differently, which `version` discloses.

## 11. Order of work

1. Clone `ku-sldg/copland-spec` into the workspace (only the 0.6.0 opam
   tarball is present); add `PROV`, `prov_procedure`, the two digest
   functions, the built-in typing and duals, JSON and notation; build
   against the dependency chain (`rocq-copland-manifest-tools`, this repo).
2. CVM: `cc_term`, the log (monad option), `invoke_PROV`, the dispatcher
   arm, the FFI port, the `bpar` log transport.
3. Proofs: the four cases and the completeness theorem.
4. Tests: a `PROV`-bearing term against asp-libs; the corner-case table of
   section 5 as cases; a `bpar` term with `PROV` after the join.
5. Tooling and pybb, in that order.
