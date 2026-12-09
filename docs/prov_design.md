# `PROV`: a Copland primitive for execution provenance

**Status: design, revised 2026-12-09.** Branch
`feature/copland-provenance`, cut at `6b19dfe`, before the side-car work
(`feature/sidecar-self-cert`, PR #14), which this design replaces as the
principled form of the same goal. Decisions were taken in discussion on
2026-12-04, 2026-12-07 and 2026-12-09; open points are marked. The spec
step is on copland-spec `feature/prov` and predates decision 9; section 11
lists what it must shed.

## 1. Goal

Let a Copland phrase state, as evidence, who executed it: the CVM binary,
the inputs that CVM was given, and the ASP binaries that produced its
evidence, each measured before it ran. The verifier appraises this with the
CVM, by the same `APPR` machinery it uses for everything else, and the
construct is explainable in one sentence of the Copland specification.

The side-car work reached most of this through two request actions outside
the language. `PROV` puts it inside the language, beside `!` (`SIG`), `#`
(`HSH`) and `?` (`APPR`).

## 2. The primitive in one sentence

Provenance has two parts with two carriers.

`PROV` certifies the executor: the CVM that is running and the four inputs
it was given. It is a constructor of `ASP`, interpreted by the evaluator
like `APPR`, emitting six slots.

`prov:asp` certifies one producer: a built-in measurement, written in the
phrase immediately before the ASP it measures, whose value is the digest of
the binary that ASP is about to run. `meas a -> a` is the unit; a phrase in
which every dispatched ASP is so preceded is *prov-complete*, and a
reference function `prov_term` produces that form from any phrase.

```
PROV -> prov_term(t) -> !        executor and inputs, then every producer beside its event
@q[ prov_term(t) ]               q measures its own binaries, where they run
```

### 2.1 Decisions taken

1. **One primitive** (2026-12-04). Executor identity, inputs and producers are
   one notion of provenance: the CVM is the producer present in every event
   and its inputs determine how every event was resolved and bundled. A
   separate executor primitive was rejected.
2. **Measure before use** (2026-12-04, restated 2026-12-09). A binary is
   measured at the dispatch that runs it, never afterwards. Under decision 9
   the measurement is its own event immediately before the dispatch.
3. **Fixed shape** (2026-12-07; six slots since decision 9). `PROV` always
   emits the same slots. No walk of the evidence type is needed to type it,
   and `eval` for it is trivial.
4. **The evidence received is the fourth input** (2026-12-07). A digest of
   the initial evidence, type and bits, as the CVM received it, replaces an
   earlier `type` slot. The output type is `eval` of the term over the input
   type (`cvm_evidence_type`), so a verifier holding the term and the input
   evidence recomputes it; the only new information was the input's shape.
5. **Expectations never come from the judged package** (2026-12-07; a rule
   for appraisers, pybb first). `APPR` hands a dual the measured event's
   arguments, so goldens ride in the unsigned evidence type. An appraiser
   must inject goldens from a source it trusts (a signed provisioning
   bundle, a blessing, a `PROV` bundle) and treat the stored type's goldens
   as noise. This closes the golden-editing attack without signing types.
6. **Glyph: open.** `?` is appraisal; `!`, `#`, `_`, `{}`, `*`, `@`, `->`,
   `-<-`, `-~-`, `<<>>`, `%`, `,` are taken. Candidates only were requested
   on 2026-12-02; none chosen.
7. ~~Log in the monad state~~. Withdrawn by decision 9; no log.
8. ~~Slot and id naming: `asps` / `prov:asps`~~. Slot removed by decision 9.
9. **Per-invocation provenance by a measurement event** (2026-12-09). The
   `asps` and `stack` slots, the dispatch log, its `bpar` transport and the
   `prov_asps_appr` dual are replaced by `prov:asp`, an evaluator-computed
   measurement written before each ASP. Attribution becomes positional and
   total: the measurement node sits directly under the node it vouches for.
   Completeness becomes a syntactic property of the term, `prov_complete`,
   checked by the appraiser, instead of a runtime theorem about a log. The
   CVM never rewrites a term: the requester applies `prov_term`.
10. **`prov:asp` is inside the CVM** (2026-12-09). Not a side-car and not an
   asp-libs binary: a branch of the dispatcher that resolves the target id
   as a dispatch of it would and digests the file, before any membership
   check. An external measurer would need measuring itself and could not be
   bound to the exec that follows.

### 2.2 Alternatives considered and rejected

- `prov t`, a `Term` wrapper desugared to `lseq (asp PROV_t) t`: binds the
  term before it runs rather than the evidence after; needs a static ASP set
  that approximates `APPR`'s duals; touches every fixpoint over `Term`.
- A separate `SELF` primitive for executor and inputs: one meaning per
  primitive, but one more construct; folded into `PROV`.
- One slot per own-place event in the evidence type, values from the log,
  with a not-dispatched mark where they disagree: attributable and
  diagnosable, but variable shape, a type walk, and the mark machinery.
  Superseded by the fixed shape (decision 3).
- A `type` slot digesting the evidence type so far: derivable from the term
  and the input evidence (decision 4); replaced by the `evidence` input.
- An `asps` slot holding the distinct `(id, digest)` pairs from a dispatch
  log in the monad state, with a `stack` digest of it (2026-12-07 to
  2026-12-09): per-id attribution only, a log field touching every lemma in
  `Verification.v`, a `bpar` log transport, and a bespoke dual. Superseded
  by decision 9, which gets per-invocation attribution with none of those.
- `A -> meas a` (measure after): would let the dispatcher report the digest
  of the handle it executed, but attests after use (decision 2) and needs
  dispatcher state across two events either way.

## 3. What one `PROV` emits

Six slots, always, each its own built-in event typed `EXTEND 1`,
`EvInSig NONE`. Outermost first in RawEv (the CVM prepends), so execution
order is the reverse:

| group | slot | holds | compares across |
|---|---|---|---|
| executor | `self` | sha256 of the running CVM executable, taken at process start | installations |
| executor | `version` | the release string | installations |
| inputs | `manifest` | sha256 of the CVM's canonical printing of the parsed manifest | one installation (paths) |
| inputs | `session` | sha256 of the canonical printing of the parsed `Attestation_Session` | one installation (paths) |
| inputs | `term` | sha256 of the canonical printing of the parsed request term | one installation (paths in args) |
| inputs | `evidence` | sha256 of the canonical printing of the initial evidence (type and bits) as received | one run |

Every slot is base64 of raw bytes, the asp-libs RawEv convention, so
`goldenbytes_appr`-style duals judge all six unchanged. Each event's
arguments name what it measured (`{"input": "manifest"}`, and so on) and
never carry runtime values, so the evidence type stays what `eval`
predicts from the term.

Built-in ids: `prov:self`, `prov:version`, `prov:input`, and `prov:asp`
(section 3a). They live in a built-in context fragment merged into every
session; a session may repeat the entries verbatim and may not retype them
(the side-car's conflict rule, kept). Duals: a golden comparison for each.

`PROV` stays one primitive rather than six `prov:*` ASPC nodes written out:
one step that cannot be partially omitted, and one glyph.

## 3a. What one `prov:asp` emits

One slot: sha256 of the binary the dispatcher resolves for the target id,
typed `EXTEND 1`, `EvInSig NONE`, with params

```
asp_paramsC "prov:asp" {"asp": <target id>}          prov_asp_params id
```

The target id is the ASP's dispatch id: the `ASPC` id, or `sig`, `hsh`,
`enc` for `!`, `#`, `*q`. `NULL`, `APPR` and `PROV` dispatch nothing and
get no measurement. Different arguments to one binary share one target id;
the arguments are already in the measured ASP's own node.

**`prov_term : Term -> Term`** replaces each dispatched `asp a` by
`lseq (asp (ASPC (prov_asp_params (dispatch_id a)))) (asp a)` and recurses
through `att`, `lseq`, `bseq`, `bpar`. The pair is a subterm, so the shape
is recognisable without flattening sequences; `a -> b` written by hand with
right-associative `->` is not that shape unless parenthesised, which is
why tools apply `prov_term` rather than authors writing measurements.

**`prov_complete : Term -> bool`** holds when every dispatched ASP occurs
only as the right component of its measurement pair. Reference definition:
`prov_term (prov_strip t) = t`, with `prov_strip` removing measurement
pairs' left components; a direct structural check is equivalent. Theorem:
`prov_complete (prov_term t) = true`.

**Where the expansion happens.** At the requester, before the term is sent:
cvm-mcp `build_run_request`, vs-copland, pybb's protocol definitions, with
`prov_term` as the one reference. The CVM executes exactly the term it
receives, so `eval` of the request predicts the type and the `term` slot
digests what ran. A `Term` constructor `prov t` was rejected (section 2.2).

**Who checks it.** The appraiser rejects a package whose term fails
`prov_complete`. Completeness is a property of the term it holds, checked
statically.

## 4. When each slot is populated

- **At process start**, before any ASP runs: the CVM parses manifest,
  session, term and initial evidence, hashes its own executable through the
  OS, and computes the four input digests. These six values are fixed for
  the run and travel in `CVM_Config` beside the manifest it already
  carries (`cc_term`, `cc_prov_static`). `self` is taken here for the same
  reason ASP digests are taken at dispatch: before anything the run executes
  could have touched the file.
- **At a `prov:asp` dispatch**: the dispatcher (`generate_ASP_dispatcher'`,
  below the proof boundary, where `asp_cb` is opaque) sees the reserved id
  before the manifest membership check, reads the target id from the args,
  resolves it exactly as a dispatch of the target would (`ASP_Mapping`,
  else `asp_bin/<id>`), and returns the file's digest through one new
  axiom, `digest_fs_location`, realised beside `make_fs_request` in the
  CakeML stubs. No file for `prov:asp` exists under `asp_bin`; the manifest
  does not list it. Nothing is cached across dispatches.
- **At `PROV`**: `invoke_PROV` assembles the six values from `CVM_Config`,
  tags six `umeas` events, and prepends the slots to the evidence. From then
  on they are ordinary bits, covered by any `SIG` that follows.

`invoke_PROV` does not go through `asp_cb`. Runtime values cannot ride in
ASP arguments without breaking `cvm_evidence_type`, so `PROV` is
evaluator-computed, as `split` and `join` are, using two axiomatised
digests, of a string and of the running executable, and the canonical
printer. The printer is not an axiom: copland-spec `JSON_Canonical.v`
defines `JSON_canonicalize` (recursive key sort) and
`JSON_canonical_string`, with permutation, sortedness and idempotence
lemmas, and an example that the canonical printing of a term decodes back
(2026-12-09). With `digest_fs_location`, three digests are axiomatised.

## 5. Coverage

There is no dispatch log. Each dispatched ASP is vouched for by the
measurement event before it, and the appraiser checks the term is
prov-complete.

**`bpar`.** The right branch runs in a subprocess CVM; its measurement
nodes are in its branch of the evidence, produced by the child against the
child's binaries. Nothing is transported at the join.

**What is and is not covered.**

| situation | covered | because |
|---|---|---|
| every `ASPC`, `!`, `#`, `*q` in a prov-complete term | yes, per invocation | its `prov:asp` node is directly beneath it |
| the same ASP twice, same or different arguments | yes, each separately | two pairs, two nodes; a changed binary shows at the exact occurrence |
| `@q[t]` | yes, by q | `prov_term` recurses into the subterm; q's CVM measures q's files |
| evidence received as input | no | this run did not dispatch them; their own `prov:asp` nodes travel in the evidence, and `evidence` binds the package as received |
| the duals `APPR` dispatches | no | generated by `appr_procedure` from the type, not written in the term; the appraiser's binaries are the appraiser's trust base (see section 10) |
| an earlier `PROV`'s own events, and `prov:asp` itself | no | their producer is the CVM, attested by `self` |

## 6. Appraisal

Every `prov:*` node is a plain golden comparison in the ordinary type walk.
For `prov:asp` the golden is keyed by the target id in the node's args, so
one map from ASP id to expected digest serves every occurrence; a changed
binary fails at its own occurrence, with the position in the type as the
reason. Before the walk the appraiser requires `prov_complete` of the term.
No bespoke dual.

Expectations come from the appraiser's trusted sources (decision 5): a
blessed `PROV -> prov_term(t) -> !` run is the new form of the side-car's
`SELFCERT`, registered on the ledger as before, and a later run's nodes are
judged against the digests it recorded, by id. A compact identity of the
binary set, if the ledger wants one, is derived there from the nodes, not
carried as a slot. For the `evidence` slot the expectation is the digest of the
input package the appraiser itself holds; for the output type it recomputes
`eval(term, input type)` with copland-evidence-tools or rust-am-lib and
compares with the type it was handed. Tampering with a stored type is caught
there, not by a signed type.

## 7. Semantics and proofs

- copland-spec: `ASP` gains `PROV`; `eval G p et (asp PROV)` wraps `et` in
  the six built-in events; `events` emits six `umeas`; `et_size` adds six.
  `prov_asp_params`, `prov_term`, `prov_strip`, `prov_complete` and the
  theorem `prov_complete (prov_term t) = true`. `prov:asp` is an ordinary
  `ASPC` to `eval`, `events` and typing (`tc_extend_in_none` with the
  fragment's entry); nothing new there. `appr_procedure` already handles
  `asp_evt` with a dual in `asp_comps`.
- CVM: `cc_term` and the startup digests in `CVM_Config`; `invoke_PROV`;
  the `prov:asp` branch of the dispatcher and `digest_fs_location`; the
  built-in fragment and conflict rule in `Session_Config_Compiler.v`; the
  FFI (vendored sha256, self path) ported from the side-car branch. No
  monad-state change, no new request action and no new response shape.
- Proofs: the four theorems of `Verification.v` gain a `PROV` case each,
  near copies of `SIG`'s since the slot count is constant. `prov:asp`
  needs no case: it is an `ASPC` through an opaque `asp_cb`.

## 8. Tooling

`ASP` enum in rust-am-lib (serde), its `eval`, and `prov_term` /
`prov_complete` ported; the `.cop` grammar in vs-copland; term builders in
cvm-mcp, with `build_run_request` applying `prov_term`; pybb's `copland.py`
and `provision.py` (`_measurement_term` strips `APPR` and must leave `PROV`
and the measurement pairs); docs. pybb's ledger replaces the side-car's
`CERT` view with a reader of the `prov:*` nodes, injects expectations by
ASP id and input name, checks `prov_complete`, and applies decision 5 to
the protocol goldens as well; the cert-bundle and blessing machinery of
ledger plan section T carries over with `SELFCERT` replaced by a blessed
`PROV -> prov_term(t) -> !` run.

## 8a. Reproducibility: the inputs as content-addressed blobs (decided 2026-12-07)

Every `PROV` slot is a hash or a list of hashes, so a package alone lets a
consumer recognise the right inputs, never recover them. Reproduction is
made possible by archiving each input in exactly the form the CVM hashed
it, so the slot value is the file's sha256 and therefore its name.

- The CVM gains a read-only command, `cvm --canonical <request> <manifest>`,
  printing the parsed manifest, session, term and initial evidence in the
  canonical form the `PROV` input digests are computed over.
- The writer (the pybb installation that ran the CVM) stores those four
  files as content-addressed blobs — `~/.pybb/blobs/<sha256>.json` locally,
  `blobs/<sha256>.json` in the evidence repository once pushed — and the
  bundle record's `request` member states, per input, the hash and both
  locations (`BlobRef`, as for the package). `request` grows from three
  blobs to four (`evidence` added) and its hashes become the CVM's.
- **The split stays**: the ledger (immudb) holds records — hashes and
  locations — never contents; the evidence repository holds the bytes;
  `mirror` records witness pushes. The `PROV` slot values are not copied
  onto the record (they are derivable from the archived package); the
  `request` hashes equal them up to hex/base64 encoding.
- A consumer starting from a record resolves each blob by stated location
  and checks its sha256; one starting from a package alone fetches
  `blobs/<slot value>.json` directly. Feeding the four files and binaries
  matching the `prov:asp` nodes to its own CVM reproduces the `PROV` slots
  and every `prov:asp` value exactly (and the evidence type, by `eval`);
  the nonce and signature differ, as they must.
- Prerequisite: the canonical printing must parse as input. The decoders for
  `Term` and `EvidenceT` constructor objects were key-order sensitive; they
  now find the body by key (copland-spec branch `fix/order-insensitive-decoders`,
  commit `af96b5e`, 2026-12-08, pinned into the opam switch from
  `~/Claude_workspace/copland-spec`). A CVM rebuilt against it accepts a
  sorted-key request and manifest and returns the same response as for the
  printer's order.
- Blobs are shared by content across runs. An appraisal's `evidence` blob
  (the judged package, canonical) duplicates bytes the input bundle already
  archived in pybb's gzip form; accepted for now.

## 9. What carries over from the side-car branch

The vendored SHA-256 and its FFI, the dispatcher's path resolution shared
with measurement, the canonical printer's key sorting, the built-in typing
fragment and its conflict rule, and the finding that the JSON decoder for
constructor objects is key-order sensitive (a sorted-key term fails to
parse; what the CVM accepts on input is a separate robustness item). The two
request actions and the `CertifiedRunResponse` record do not.

## 10. Limits

- `prov:asp` digests a path; the dispatch that follows opens it again.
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
- The duals `APPR` dispatches are not measured (section 5). If a deployment
  needs it, `appr_procedure` can emit a `prov:asp` node before each dual, a
  spec change of the same kind as `prov_term` applied to the generated type.
- One node and 32 bytes per dispatched ASP, so roughly twice the events of
  the bare phrase.

## 11. Order of work

Done: the order-insensitive decoder (`fix/order-insensitive-decoders`,
2026-12-08, PR #4); on copland-spec `feature/prov` (2026-12-08/09) the
`PROV` constructor with eight slots, `tc_prov`, lemma cases, JSON, the
canonical printer `JSON_Canonical.v`, and examples.

1. copland-spec, revise `feature/prov` to decision 9. Remove `prov_asps_*`,
   `prov_stack_*`, the two slots, their two `tc_prov` premises and lookup
   steps; six-slot examples. Add `prov_asp_aspid`, `prov_asp_params`,
   `dispatch_id`, `prov_term`, `prov_strip`, `prov_complete`, the
   completeness theorem, and examples. Nothing else in TypeSys changes.
2. manifest-tools: `asp_manifest_update` gains `| PROV => res m`; pin.
3. CVM: `CVM_Config` additions and startup digests; `invoke_PROV` (six
   slots); the `prov:asp` dispatcher branch and `digest_fs_location`; the
   built-in fragment and conflict rule; the FFI port from the side-car
   branch. Nothing from the log design is built.
4. Proofs: the four `PROV` cases.
5. Tests: `PROV -> prov_term(t) -> !` against asp-libs for the cvm-mcp
   protocols; a repeated ASP; a `bpar` term; a term failing `prov_complete`
   rejected at appraisal; `cvm --canonical`.
6. Tooling and pybb: rust-am-lib, vs-copland, cvm-mcp (`prov_term` in
   `build_run_request`), pybb ledger reader and blessing with decision 5
   and the four canonical input blobs of section 8a.
