# `prov t`: a Copland term for execution provenance

**Status: design, revised 2026-12-09 (third form).** Branch
`feature/copland-provenance`, cut at `6b19dfe`, before the side-car work
(`feature/sidecar-self-cert`, PR #14), which this design replaces as the
principled form of the same goal. Decisions were taken in discussion on
2026-12-04, 2026-12-07, 2026-12-08 and 2026-12-09; open points are marked.
The spec work on copland-spec `feature/prov` implements the second form
(a `PROV` primitive) and is revised by section 11.

## 1. Goal

Let a Copland phrase state, as evidence, who executed it: the CVM binary,
the inputs that CVM was given, and the ASP binary behind every event it
produced, each measured before it ran. The verifier appraises this with the
CVM, by the same `APPR` machinery it uses for everything else, and the
construct is explainable in one sentence of the Copland specification.

The side-car work reached most of this through two request actions outside
the language. `prov t` puts it inside the language.

## 2. The construct in one sentence

`prov t` runs `t` with provenance: it first measures the executing CVM and
the four inputs it was given, then runs `t` with every dispatched ASP
measured, immediately before it runs, by an ASP internal to the CVM.

It is a constructor of `Term`, `prov : Term -> Term`, and the only new
construct. Clients, or an API above them, write it; the CVM interprets it
by elaborating it once, at intake, into a core term the existing CVM runs
unchanged:

```
prov t   ⟼   stack -> t'
```

where `stack` is the six executor measurements and `t'` is `t` with each
dispatched `asp a` replaced by `(meas a) < a`, a branch in which the
measurement receives no evidence and `a` receives all of it.

```
prov (hashfile -> !)          the whole phrase, with provenance
prov hashfile -> !            provenance of the measurement; the signature outside it
@q[ prov t ]                  q measures itself and its own binaries
```

### 2.1 Decisions taken

1. **One construct** (2026-12-04, restated 2026-12-09). Executor identity,
   inputs and producers are one notion of provenance, carried by one term
   constructor. The `PROV` `ASP` primitive of the second form is withdrawn:
   its six slots are ordinary built-in measurements the elaboration emits.
2. **Measure before use** (2026-12-04). A binary is measured at the dispatch
   that runs it, never afterwards. Here the measurement is the left branch
   of the `bseq` whose right branch is the dispatch.
3. **Branch, not sequence** (2026-12-09). `(meas a) < a`, so `a` receives
   exactly the evidence it would have received without `prov`, and the
   digest sits beside its node rather than beneath it. A sequence would
   have fed the digest into `a`'s input, changing what a signature signs
   and what a hash hashes.
4. **The evidence received is the fourth input** (2026-12-07). A digest of
   the initial evidence, type and bits, as the CVM received it. The output
   type is `eval` of the written term over the input type, so a verifier
   holding the term and the input evidence recomputes it.
5. **Expectations never come from the judged package** (2026-12-07; a rule
   for appraisers, pybb first). `APPR` hands a dual the measured event's
   arguments, so goldens ride in the unsigned evidence type. An appraiser
   must inject goldens from a source it trusts and treat the stored type's
   goldens as noise.
6. **Elaboration is in the CVM and in the spec, never in clients**
   (2026-12-09). Clients write `prov t`. The CVM elaborates at intake. The
   spec defines the elaboration, `prov_elab`, and the semantics of a term
   with `prov` in it as the core semantics of its elaboration, so `eval` of
   the written term predicts the type the CVM produces. `meas a` and the
   stack measurements never appear in a request, a stored protocol or an
   archived term; they appear only in evidence.
7. **`meas a` is inside the CVM** (2026-12-09). A branch of the dispatcher,
   taken before the manifest membership check, that resolves the binary
   for `a` exactly as a dispatch of `a` would and returns its digest. Not a
   side-car and not an asp-libs binary: an external measurer would need
   measuring itself and could not be bound to the exec that follows. The
   six stack measurements use the same branch, returning values taken at
   process start.
8. **`prov:asp` repeats the membership check** (2026-12-09). The branch
   checks the target id against the manifest's `asps` set before resolving
   it, returning `Unavailable` exactly as the dispatch of the target would.
   Wrapping a term in `prov` therefore never changes which terms fail, only
   what the successful ones carry. Without the check an unregistered target
   would fail on a missing-file `Runtime` error at the measurement instead.
9. **Manifests may list the `prov:*` ids** (2026-12-09). The manifest
   generator elaborates before walking the term, so the ids land in `asps`
   like any other. The dispatcher branch answers before the set is
   consulted, so the entries are inert; they double as a declaration that
   the attester supports provenance. No filtering.
10. **Glyph for `prov`: open.** `prov t` is the working form.

11. **Canonical input digests stay** (2026-12-09, reviewed and kept).
   The `prov:input` slots are digests of the CVM's key-sorted printing of
   each parsed input, not of the bytes received or of the plain printer's
   output. Reviewed for removal since pybb, the only sender today, archives
   exactly what it sends and would be served by any deterministic printer.
   Kept because the sorted form (a) makes "same configuration" independent
   of which tool wrote the bytes, so a second producer (manifest-tools, a
   hand edit, `jq`) cannot raise a false provenance failure, (b) pins the
   digest to the value rather than to the JSON library's internal map
   order, so a dependency change cannot silently redefine stored digests,
   and (c) is the order half of a reproducible printing for verifiers with
   another implementation (the spacing half is RocqJSON's printer, not
   specified). Cost: `JSON_Canonical.v`, 139 lines, nearly half of the spec
   PR. The sender-sorts-keys convention was the considered alternative.

### 2.2 Alternatives considered and rejected

- A `PROV` `ASP` primitive with eight slots, the eighth a dispatch log of
  distinct `(id, digest)` pairs (2026-12-07 to 2026-12-09): per-id
  attribution only, a log field in the monad state touching every lemma in
  `Verification.v`, a `bpar` log transport, a bespoke dual.
- A `PROV` primitive for the executor plus `meas a` pairs written into the
  term by the requester (2026-12-09, first draft of this revision):
  clients see an expanded term twice the size of what they wrote, and the
  appraiser needs a completeness check on it.
- A positional `PROV` that reaches back over everything feeding it, like
  `?`: non-local, needs a dataflow rule in the elaboration, and is only
  sugar for `prov t -> stack`.
- `(meas a) -> a`, a sequence: decision 3.
- A separate `SELF` primitive for executor and inputs; a `type` slot
  digesting the evidence type so far: superseded as in earlier revisions.

## 3. The elaboration

Built-in ids: `prov:self`, `prov:version`, `prov:input` (args name the
input), `prov:asp` (args name the target). All typed `EXTEND 1`,
`EvInSig NONE`, in a built-in context fragment the CVM merges into every
session at intake (`merge_prov_context`, one pass per map): the caller
writes the context, but these entries are the CVM's. A caller's copy is
accepted only verbatim; a different entry, or a `prov:*` id the release
does not serve, is refused, because the `input:session` digest is over the
session as written and a silent substitution would misdescribe the run.
The merge is idempotent, since the merged session is what `bpar`
subprocesses and remote places receive. Proved in `Prov.v`
(2026-12-10): `merge_prov_map_spec` characterises success (the result is
the caller's non-prov entries in order, and every prov entry it wrote
matched the built-in); `merge_prov_context_keeps_types`/`_comps` give no
silent substitution; `merge_prov_context_idem` gives idempotence.

```
stack      = prov:self -> prov:version
             -> prov:input{manifest} -> prov:input{session}
             -> prov:input{term} -> prov:input{evidence}

meas a     = asp (ASPC (asp_paramsC "prov:asp" {"asp": dispatch_id a}))

measure (asp a)        = bseq right_path (meas a) (asp a)   if a dispatches
measure (asp a)        = asp a                              otherwise
measure (att q t)      = att q (measure t)
measure (lseq t1 t2)   = lseq (measure t1) (measure t2)     and bseq, bpar alike
measure (prov t)       = measure t                          nested blocks collapse

prov_elab (prov t)     = lseq stack (measure (prov_elab t))
prov_elab (other)      = structural recursion
```

`dispatch_id` is the id the dispatcher would resolve: the `ASPC` id, or
`sig`, `hsh`, `enc` for `!`, `#`, `*q`. `NULL` and `APPR` dispatch nothing
and are not measured. A `prov:*` node is never itself measured
(`is_prov_id`, 2026-12-10; before that a hand-written one inside a block
was wrapped and failed at dispatch), so `measure` is idempotent on its own
output and a client may write a `prov:*` id bare, inside or outside a
block, to take one slot à la carte. `right_path` gives the left
branch `mt_evt` and the right branch the evidence (decision 3).

Facts to prove: `prov_elab t` contains no `prov` node; `prov_elab` is
idempotent; on a term without `prov` it is the identity.

## 4. Semantics and the spec

The existing `eval`, `events`, `events_size` and `typeof` are the core
semantics, over terms without `prov`. On a `prov` node `eval`, `events_fix`
and `events_size` return an error and `typeof` has no rule, so a `prov`
node never types; the eight inductions over `Term` in TypeSys gain a case
that inversion closes, and `typeof_fix` gains an `inright` arm.

The semantics of a written term is the core semantics of its elaboration:
`eval G p e t` for a client is `eval_core G p e (prov_elab t)`, and so for
events and typing. This is the only semantic content `prov` has.
`meas a` and the stack nodes are ordinary `ASPC`s to every core function:
typed by `tc_extend_in_none` with the fragment's entry, appraised by
`appr_procedure` with the dual the fragment names.

Abstract functions realised by the CVM, all `Admitted` like
`make_fs_request`: `digest_string`, `digest_self`, `digest_fs_location`.
The canonical printer is defined, not axiomatised: copland-spec
`JSON_Canonical.v`, `JSON_canonicalize` with permutation, sortedness and
idempotence lemmas. The spec carries no examples; the concrete checks are
`test/prov_term.py` here, against the binary.

## 5. The CVM

- **At process start**, before any ASP runs: parse manifest, session, term
  and initial evidence; hash the own executable through the OS; compute the
  four input digests. These six values (`Prov_Static`, Prov.v) are fixed for
  the run and are closed over by the dispatcher the session compiler builds,
  so the monad and its proofs are untouched.
- **At intake**: `prov_elab` on the request term, above the monad. The core
  CVM runs the result; `copland_compile` has a failing arm for a `prov`
  node, which intake has removed. The `term` input digest is of the term as
  written.
- **At a `prov:*` dispatch**: `generate_ASP_dispatcher'` sees a reserved id
  before the membership check. For `prov:asp` it reads the target id from
  the args, resolves it exactly as a dispatch of the target would
  (`ASP_Mapping`, else `asp_bin/<id>`), and returns the file's digest
  through `digest_fs_location`, realised beside `make_fs_request` in the
  CakeML stubs, after checking the target is in `asps` (decision 8). For the
  stack ids it returns the stored startup values. No process is started;
  no file for any `prov:*` id exists under `asp_bin`; the ids may appear in
  `asps` (decision 9) but are never looked up there.
- **Everything else is unchanged.** No monad-state change, no new request
  action, no new response shape: a `RUN` whose term contains `prov` returns
  an ordinary `ProtocolRunResponse` whose type is `eval` of the written
  term.

`@q[prov t]` needs nothing of q beyond the same CVM: the parent elaborates
the whole term, so q receives a core subterm whose `prov:*` nodes it
executes as reserved dispatches against its own startup values and files.
`bpar` likewise: the child process receives a core branch. In both cases
the forwarded session is the parent's compiled one, fragment merged, which
q's conflict check accepts verbatim; q's `term` and `session` digests are
therefore of what q received, not of the requester's inputs.

## 6. The evidence

For `prov t`, from the inside out: the six stack nodes, then `t`'s shape in
which each dispatched ASP node has become `split_evt (meas node) (a node)`,
with `a`'s input beneath `a` exactly as without `prov`. Each measurement
sits beside the node it vouches for, with the target's id in its own
params, so the type alone says which digest belongs to which dispatch.
Repeated ASPs are repeated pairs; a changed binary shows at its exact
occurrence. Every `prov:*` value is base64 of 32 bytes, the asp-libs RawEv
convention.

| situation | covered | because |
|---|---|---|
| every `ASPC`, `!`, `#`, `*q` inside `prov t` | yes, per invocation | its `meas` node is beside it |
| the same ASP twice, same or different arguments | yes, each separately | two pairs, two nodes |
| `@q[t']` inside `prov t` | yes, by q | `measure` recurses into the subterm; q's CVM measures q's files |
| evidence received as input | no | this run did not dispatch them; their own `prov:*` nodes travel in the evidence, and `evidence` binds the package as received |
| the duals `APPR` dispatches | no | generated by `appr_procedure` from the type, not written in the term; the appraiser's binaries are the appraiser's trust base (section 10) |
| the `prov:*` nodes themselves | no | their producer is the CVM, attested by `prov:self` |

## 7. Appraisal

Every `prov:*` node is a plain golden comparison in the ordinary type walk.
For `prov:asp` the golden is keyed by the target id in the node's args, so
one map from ASP id to expected digest serves every occurrence; a changed
binary fails at its own occurrence. No bespoke dual and no completeness
check: `prov t` covers all of `t` by construction, and whether a package
has provenance at all is visible in the written term.

Expectations come from the appraiser's trusted sources (decision 5): a
blessed `prov t -> !` run is the new form of the side-car's `SELFCERT`,
registered on the ledger as before, and a later run's nodes are judged
against the digests it recorded, by id and by input name. For the
`evidence` node the expectation is the digest of the input package the
appraiser itself holds; for the output type it recomputes `eval` of the
written term with copland-evidence-tools or rust-am-lib and compares.

## 8. Tooling

`Term` gains `prov` in rust-am-lib (serde) with `prov_elab` ported beside
`eval`; the `.cop` grammar in vs-copland; a `term_prov` builder in cvm-mcp;
pybb's `copland.py` and `provision.py` (`_measurement_term` strips `APPR`
and must leave `prov`); docs. pybb's ledger replaces the side-car's `CERT`
view with a reader of the `prov:*` nodes, injects expectations by ASP id
and input name, and applies decision 5 to the protocol goldens as well; the
cert-bundle and blessing machinery of ledger plan section T carries over
with `SELFCERT` replaced by a blessed `prov t -> !` run. Display tooling may
fold a `(meas a) < a` split back to `a` when showing an evidence type.

## 8a. Reproducibility: the inputs as content-addressed blobs (decided 2026-12-07)

Every `prov:*` value is a hash, so a package alone lets a consumer
recognise the right inputs, never recover them. Reproduction is made
possible by archiving the four inputs and re-running them.

- The writer (the pybb installation that ran the CVM) stores the manifest,
  session, term and initial evidence it sent as content-addressed blobs,
  `~/.pybb/blobs/<sha256>.json` locally and `blobs/<sha256>.json` in the
  evidence repository once pushed; the bundle record's `request` member
  states, per input, the hash and both locations (`BlobRef`, as for the
  package). The hash names the bytes; the `input:*` slot is in the package.
- **The split stays**: the ledger (immudb) holds records, hashes and
  locations, never contents; the evidence repository holds the bytes;
  `mirror` records witness pushes. The `prov:*` values are not copied onto
  the record.
- A consumer resolves each blob by stated location, checks its sha256, and
  feeds the four to its own CVM as a request. The `input:*` slots depend
  only on the parsed values (section 4: keys sorted), so the re-run
  reproduces them exactly, with `self` and `version` disclosing whether it
  is the same release; with binaries matching the `prov:asp` nodes it
  reproduces every `prov:*` value (and the evidence type, by `eval`). The
  nonce and signature differ, as they must. No reader hashes anything.
- A `cvm --canonical` mode that reprinted the inputs with their digests
  (2026-12-09) was removed 2026-12-10: a run of the archived request gives
  the same digests through the normal path.
- The decoders for `Term` and `EvidenceT` constructor objects find the body
  by key (copland-spec PR #4, 2026-12-08), so a reprinted input parses.
- Blobs are shared by content across runs. An appraisal's `evidence` blob
  duplicates bytes the input bundle already archived in pybb's gzip form;
  accepted for now.

## 8b. Deferred: the reference as evidence, appraised differentially (explored 2026-12-10)

Today the appraiser's operator (pybb) supplies both the **values** a
`prov:*` slot is judged against and the **coverage**, which slots are
judged, by writing `golden_b64` into the measured package's unsigned type.
`goldens_check` audits both after the fact. This section records the design
that removes pybb from both, and why it takes the shape it does. Not
implemented; the ordering and the open question are at the end.

**Facts about the CVM that constrain any design** (`invoke_APPR'`):

- A dual sees the raw evidence of its own subtree only. At a `split_evt`
  the raw list is peeled into the two halves before recursing, so a dual in
  one branch never receives bytes from a sibling. A reference placed beside
  the measurement is therefore invisible to the measurement's duals.
- A dual's args are the measured event's args (`asp_paramsC appr_id args`).
  That is the only reason goldens ride in the type.
- An ASP receives `ASP_ID`, `ASP_ARGS`, `RAWEV` and nothing else: no
  evidence type, no session. An ASP cannot lay evidence out by itself.

**Rejected on the way.** (1) A whole-evidence appraiser ASP receiving the
reference and the measurement in one raw list, with a per-slot label list
(`asp_id`, args, place, path) added to `ASPRunRequest` so it could find the
`prov:*` slots by name. Works, and the trust argument holds (values must be
members of the signed reference; coverage from the CVM's labels; a block
must be complete), but it flattens the tree into positions and makes an ASP
reconstruct what the CVM already knew. Judged less principled than
appraising on the evidence structure. (2) Positional comparison against a
reference of the same term: a needless restriction; comparison is by slot
name, so the reference may be any `prov` run that ran the measured ASPs.

**The structural design.** The comparison lives in the appraisal walk,
which already is a structural recursion over the evidence type.

- The reference `R`, a signed `prov` package of the same stack, is placed
  above the measured package `P` as an extension: evidence type
  `asp_evt q (prov:ref, args) type_P`, raw `RawEv_R ++ RawEv_P`. `prov:ref`
  is a reserved id like the other `prov:*` ids; an appraiser-side ASP that
  reads `R` from its args and emits its slots produces it honestly, so the
  CVM builds the type itself.
- `appr_procedure'` gains one case. At `asp_evt _ (prov:ref, _) e'` it checks
  `R`'s type against `e'` with `equiv_EvidenceT`, then appraises `e'`
  **differentially**: the walk carries `R`'s raw slots beside `P`'s, peeled
  in lockstep (the types agree), and at every `prov:*` event the dual
  receives the pair, reference slot and measured slot, as its evidence. Every
  other event is appraised as today, so `sig_appr` verifies `R`'s own
  signature when the walk reaches it. `invoke_APPR'` mirrors the case with
  one extra `RawEv` threaded through the recursion.
- The dual for `prov:*` events compares two slots and takes no golden.
  `golden_b64` disappears from the evidence type, and with it
  `inject_prov_goldens` and the reader-side `goldens_check`.
- Provable in the spec: every `prov:*` event of `P` is judged against the
  same-positioned slot of `R`; the result type is still `eval` of the term.

**What the appraiser then supplies, and what remains trusted.** pybb hands
over `R`'s bytes, chosen by the blessing, and nothing about values or
coverage. The evidence type of `P` is still an unsigned claim, as everywhere
in Copland; readers recompute it as `eval` of the archived term. The
remaining operator choice, *which* signed `R`, is closed by a later step:
an operator-signed blessing verified inside the run.

**Scope of comparison by slot class** (section 10): `self`, `version`,
`asp:<id>` compare across installations with the same release and builds;
`input:manifest`, `input:session`, `input:term` within one installation;
`input:evidence` only for protocols that start from empty evidence. For a
multi-place `M` the names should carry the place (`asp:<id>@<plc>`), since
`@q[prov t]` measures `q`'s binaries. `R` must have run every ASP id `M`
runs; a name `R` lacks fails closed. A block under a `WRAP` cannot be
appraised this way until unwrapped; the duals `APPR` dispatches remain
unmeasured (section 6).

**Open question: how `prov:ref` is typed.** The `prov:*` typings are fixed
by the release (`EXTEND 1`, section 3), but `prov:ref` extends by the size
of `R`, which depends on the protocol. Three options, in order of change:

1. A reserved id whose `EXTEND n` the caller writes into the session, the one
   exception to the merge rule, with `n` checked against `et_size` of `R`'s
   type at appraisal. Preferred: `prov:ref` stays an ordinary `EXTEND` event
   whose only special property is how the walk treats what lies beneath it.
2. A new `EvidenceT` constructor `ref_evt e_R e_P` with its own `et_size` and
   appraisal case. Clean, but touches every function over `EvidenceT`.
3. A new `ASP` constructor `APPR_REF` over `split_evt R P`. Explicit in the
   term, but a new core construct.

**Order of work when taken up.** copland-spec: the `prov:ref` id, the
`appr_procedure'` case and its lemma; CVM: the `invoke_APPR'` case and the
typing check; asp-libs: `ref_pkg` (emit the reference from args) and a
two-slot `prov` dual, replacing `goldenbytes_appr` for `prov:*` in
`Built_In_Params`; pybb: pass `R` in the appraisal term, delete the golden
injection and `goldens_check`, re-record fixtures. Fallback without any CVM
change: the rejected whole-evidence ASP with positional comparison against a
reference of the same term, which still moves the values onto a signed
package.

## 9. What carries over from the side-car branch

The vendored SHA-256 and its FFI, the dispatcher's path resolution shared
with measurement, the canonical printer's key sorting, the built-in typing
fragment and its conflict rule, and the finding that the JSON decoder for
constructor objects was key-order sensitive. The two request actions and
the `CertifiedRunResponse` record do not.

## 10. Limits

- `meas a` digests a path; the dispatch that follows opens it again.
  Closing the window means the dispatcher opens once at the measurement,
  hashes that handle, and executes the same handle at the next dispatch
  (`fexecve` on Linux, not on macOS): a small handle table in the stub,
  below the proof boundary. Without it the guarantee is the file at that
  path at that moment, which a read-only `asp_bin` makes sufficient.
- Shared libraries an ASP loads, and files it reads at run time, are not
  measured.
- `session`, `term` and `evidence` digests carry paths and compare only
  within an installation; `self`, `version` and every `prov:asp` value
  compare across installations.
- Digests are of this CVM release's canonical printing; a different release
  may print differently, which `version` discloses.
- The duals `APPR` dispatches are not measured (section 6). If a deployment
  needs it, `appr_procedure` can emit a `meas` beside each dual, an
  elaboration of the same kind applied to the generated type.
- One split with one measurement per dispatched ASP: each ASP event becomes
  four events (split, measurement, the ASP, join) and its node gains a
  sibling.
- **The goldens come from the appraiser's operator.** pybb injects each
  `prov:*` slot's expectation into the evidence type before the appraisal
  run; the CVM compares faithfully but cannot tell where the value came from.
  pybb's reader-side check (`goldens_check`, 2026-12-09) compares the
  goldens a run received, bound by its own `input:evidence` slot, with the
  reference its record names. The structural fix is section 8b, deferred.


## 11. Order of work

Done: the order-insensitive decoder (`fix/order-insensitive-decoders`,
PR #4, 2026-12-08); on copland-spec `feature/prov` (2026-12-08/09) the
built-in ids and params in `Built_In_Params.v`, the canonical printer
`JSON_Canonical.v`, and, to be removed, the `PROV` `ASP` primitive.

1. copland-spec, revise `feature/prov`. Remove the `PROV` constructor and
   everything built for it: `prov_evt`, `tc_prov`, `prov_lookup_dec`, the
   `typeof_fix` block, the TypeSys cases, the `eval`/`events_size`/
   `asp_events` arms, the JSON entry, `prov_name_constant`, `prov_evt`'s
   examples; `prov_asps_*`/`prov_stack_*`. Keep the four built-in ids and
   their params, add `prov_asp_params`. Add `prov : Term -> Term` with its
   21 mechanical cases (error arms, no typing rule, one `inright`, eight
   inversion cases, JSON, `DecEq`, `term_size`). Add `Prov_Elab.v`:
   `dispatch_id`, `meas`, `stack_term`, `measure`, `prov_elab`, the three
   facts of section 3, and examples: elaboration of `prov (hashfile -> !)`,
   the type `eval` predicts for it, nested blocks collapsing.
2. manifest-tools (done 2026-12-09, `feature/prov`): the generator
   elaborates first; the place helpers recurse; pinned.
3. CVM (done 2026-12-09, `feature/copland-provenance`): startup digests
   (`Prov_Static`); `prov_elab` at intake and the failing `build_cvm` arm;
   the `prov:*` dispatcher branch and `digest_fs_location`; the built-in
   fragment and conflict rule; the hashing FFI ported from the side-car
   branch; six vacuous `prov` cases in `Verification.v` (the other six close
   by themselves); `test/prov_term.py`, 23 checks against asp-libs.
4. Tests (done 2026-12-09, `test/prov_term.py`, 31 checks): a repeated
   ASP; nesting; `@q[prov t]` and `prov (@q[t])` against a second place run
   by cvm-mcp's `am_place.py`. The `bpar` checks (block outside and inside
   the branches) return with the parallel-execution branch (cvm#13).
   `prov t -> !` over the cvm-mcp protocols moves to step 5 with the
   `term_prov` builder.
5. Tooling and pybb (done 2026-12-09): rust-am-lib `feature/prov`
   (`Term::prov`, `prov::prov_elab`, tests); cvm-mcp `feature/prov`
   (`term_prov`, `run_protocol(prov=)`, `scripts/prov_sweep.py`);
   vs-copland deferred; pybb `ledger` branch
   per `pybb/docs/ledger_plan.md` section U: schema v4, `prov` policy,
   `ledger_prov.py` (reference, blessing, `verify_prov`, `reproduce`), the
   four input blobs of section 8a, `pybb2` recreated. Verified
   shapes: the measurement `prov (M) -> !`; the appraisal wraps its nonce
   after `APPR` (`prov (APPR)` fails: `APPR` judges the block's own events
   with no golden; `CPY` is not decoded).
