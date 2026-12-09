# `PROV`: a Copland primitive for execution provenance

**Status: design, revised 2026-12-07. No code yet.** Branch
`feature/copland-provenance`, cut at `6b19dfe`, before the side-car work
(`feature/sidecar-self-cert`, PR #14), which this design replaces as the
principled form of the same goal. Decisions were taken in discussion on
2026-12-04 and 2026-12-07; open points are marked.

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

`PROV` certifies the execution of the evidence so far: the CVM that produced
it, the four inputs that CVM was given, and the ASP binaries this run has
dispatched, each measured when it was dispatched.

It is a constructor of `ASP`, interpreted by the evaluator like `APPR`, not
dispatched to one external ASP. Its position in a phrase is a step:

```
t -> PROV -> !            certify what produced t's evidence, then sign both
PROV -> t -> PROV -> !    executor and inputs before anything ran, producers after
@q[ t -> PROV ]           q certifies its own producers, where it ran
```

### 2.1 Decisions taken

1. **One primitive** (2026-12-04). Executor identity, inputs and producers are
   one notion of provenance: the CVM is the producer present in every event
   and its inputs determine how every event was resolved and bundled. A
   separate executor primitive was rejected.
2. **Measure at dispatch, emit at `PROV`** (2026-12-04). A postfix `PROV`
   that hashed binaries when it ran would attest files after their use.
3. **Fixed shape** (2026-12-07). `PROV` always emits eight slots. The list of
   dispatched ASPs is the content of one slot, not one slot per event. No
   walk of the evidence type is needed to type `PROV`, and `eval` for it is
   trivial.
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
7. **Log in the monad state: recommended, open.** See section 5.
8. **Slot and id naming** (2026-12-08). The dispatched-ASP slot is `asps`,
   id `prov:asps`, matching its dual `prov_asps_appr`; it was `producers`
   in earlier drafts.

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

## 3. What one `PROV` emits

Eight slots, always, each its own built-in event typed `EXTEND 1`,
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
| producers | `asps` | canonical JSON array of the distinct `{"asp": id, "digest": b64}` pairs this run has dispatched so far, sorted by id then digest | installations, by content |
| producers | `stack` | sha256 of the `asps` slot's bytes | installations |

Every slot is base64 of raw bytes, the asp-libs RawEv convention, so
`goldenbytes_appr`-style duals judge seven of the eight unchanged. Each
event's arguments name what it measured (`{"input": "manifest"}`, and so
on) and never carry runtime values, so the evidence type stays what `eval`
predicts from the term.

Built-in ids (working names): `prov:self`, `prov:version`, `prov:input`,
`prov:asps`, `prov:stack`. They live in a built-in context fragment
merged into every session; a session may repeat the entries verbatim and may
not retype them (the side-car's conflict rule, kept). Duals: a golden
comparison for all but `asps`, which has `prov_asps_appr` (section 6).

**`asps` normalisation.** Sorted, so a `bpar` branch whose parallel
order varies gives the same bytes every run. Distinct pairs, so an ASP
dispatched three times from one binary is one entry, while an ASP whose
binary changed between two dispatches is two entries with the same id, which
is itself the finding. The evidence type still carries every event, so
multiplicity is not lost, only not repeated here.

**Why `stack` beside `asps`.** `asps` is signed, so `stack` adds
no integrity. It is the compact identity: one value a ledger indexes, a
blessing names, and two installations compare without parsing. The dual
checks the two agree.

## 4. When each slot is populated

- **At process start**, before any ASP runs: the CVM parses manifest,
  session, term and initial evidence, hashes its own executable through the
  OS, and computes the four input digests. These six values are fixed for
  the run and travel in `CVM_Config` beside the manifest it already
  carries (`cc_term`, `cc_prov_static`). `self` is taken here for the same
  reason ASP digests are taken at dispatch: before anything the run executes
  could have touched the file.
- **At each dispatch**: `do_asp` resolves the ASP's path exactly as it will
  execute it (`ASP_Mapping`, else `asp_bin/<id>`), reads the file, hashes
  it, appends `(id, digest)` to the log, then executes. One entry per
  dispatch, never cached across dispatches of the same id.
- **At `PROV`**: `invoke_PROV` assembles the eight values from `CVM_Config`
  and the log as it stands, tags eight `umeas` events, and prepends the
  slots to the evidence. From then on they are ordinary bits, covered by any
  `SIG` that follows.

`invoke_PROV` does not go through `asp_cb`. Runtime values cannot ride in
ASP arguments without breaking `cvm_evidence_type`, so `PROV` is
evaluator-computed, as `split` and `join` are, using three axiomatised
primitives: sha256 of a string, sha256 of the running executable, and the
canonical printer (Rocq: `to_JSON` then `JSON_to_string` with object keys
sorted, `ASP_ARGS` included). The printer is not an axiom: copland-spec
`JSON_Canonical.v` defines `JSON_canonicalize` (recursive key sort) and
`JSON_canonical_string`, with permutation, sortedness and idempotence
lemmas, and an example that the canonical printing of a term decodes
back (2026-12-09). Only the two digests remain axiomatised.

## 5. The dispatch log

**Where it lives.** Two choices:

- *In the monad state* (`cvm_st` gains a log field; `do_asp` appends;
  `invoke_PROV` reads). The completeness property (section 7) is then a
  theorem. Every lemma in `Verification.v` destructs `cvm_st`, so the field
  touches all of them, as the `CVM_Config` refactor for `bpar` did.
  **Recommended.**
- *Below the boundary* (a table in the dispatcher stub). No proof changes;
  the property is an axiom on the callback, true by inspection.

**`bpar`.** The right branch runs in a subprocess CVM whose dispatches are
in the child's log. The subprocess bundle's response must carry the child's
log, and `collect_par_subprocess` merges it before anything that follows the
join; a child response without a log is rejected, never silently accepted.
A `PROV` inside the right branch runs in the child and reports the child's
log, which is the right scope for it.

**What is not in the list, and why that is right.**

| situation | `asps` | because |
|---|---|---|
| evidence received as input (an appraisal run over a measurement package) | does not list the measurement's ASPs | this run did not dispatch them; the measurement's own `PROV`, if any, travels in the evidence, and `evidence` binds the package as received |
| `@p[t]` where `p` is this place id | does not list the remote process's ASPs | another process; a `PROV` inside the subterm speaks for it |
| `@q[t]` without a `PROV` inside | says nothing about `q` | phrase-level completeness, for negotiation and appraiser requirements |
| an earlier `PROV`'s own events | not listed | their producer is the CVM, already `self` |
| `PROV` first, on empty evidence | empty array | the before-view of `PROV -> t -> PROV` |

## 6. Appraisal

Seven slots: plain golden comparison. `asps`: a `prov_asps_appr` dual
(asp-libs) that parses the array and takes, as goldens, a map from ASP id to
expected digest plus two policy flags, `require_all` (every expected id
present with its digest) and `allow_extra` (ids outside the map pass or
fail); one verdict with a reason naming the first disagreement. It also
checks `stack` equals sha256 of the `asps` bytes.

Expectations come from the appraiser's trusted sources (decision 5): a
`PROV -> !` run is the new form of the side-car's `SELFCERT`, blessed and
registered on the ledger as before, and a later run's slots are judged
against it. For the `evidence` slot the expectation is the digest of the
input package the appraiser itself holds; for the output type it recomputes
`eval(term, input type)` with copland-evidence-tools or rust-am-lib and
compares with the type it was handed. Tampering with a stored type is caught
there, not by a signed type.

## 7. Semantics and proofs

- copland-spec: `ASP` gains `PROV`; `eval G p et (asp PROV)` wraps `et` in
  the eight built-in events; `events` emits eight `umeas`; `et_size` adds
  eight. `appr_procedure` already handles `asp_evt` with a dual in
  `asp_comps`; the built-in fragment supplies them. Two abstract functions
  realised by the CVM: `digest_string : string -> BS` and
  `digest_self : unit -> BS`, both `Admitted` like `make_fs_request`.
- CVM: `cc_term` and the startup digests in `CVM_Config`; the log; `do_asp`
  recording; `invoke_PROV`; the built-in fragment and conflict rule in
  `Session_Config_Compiler.v`; the FFI (vendored sha256, self path) ported
  from the side-car branch; the `bpar` log transport. No new request action
  and no new response shape: a `RUN` whose term contains `PROV` returns an
  ordinary `ProtocolRunResponse`.
- Proofs: the four theorems of `Verification.v` gain a `PROV` case each,
  near copies of `SIG`'s since the slot count is constant. One new theorem,
  with the log in the monad: at a `PROV`, the `asps` slot is the
  canonical encoding of the distinct pairs in the log, and every `do_asp`
  before it in the trace put its pair there.

## 8. Tooling

`ASP` enum in rust-am-lib (serde) and its `eval`; the `.cop` grammar in
vs-copland; term builders in cvm-mcp; pybb's `copland.py` and
`provision.py` (`_measurement_term` strips `APPR` and must leave `PROV`);
`prov_asps_appr` in asp-libs; docs. pybb's ledger replaces the side-car's
`CERT` view with a reader of the eight `prov:*` events, injects expectations
by ASP id and input name, and applies decision 5 to the protocol goldens as
well; the cert-bundle and blessing machinery of ledger plan section T carries
over with `SELFCERT` replaced by a `PROV -> !` run.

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
  matching `asps` to its own CVM reproduces the `PROV` slots exactly
  (and the evidence type, by `eval`); the nonce and signature differ, as
  they must.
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

- Digest-then-execute by path leaves a window of microseconds; executing
  the hashed bytes closes it on Linux (`fexecve`) and not on macOS. A
  dispatcher property.
- Shared libraries an ASP loads, and files it reads at run time, are not
  measured.
- `session`, `term` and `evidence` digests carry paths and compare only
  within an installation; `self`, `version`, `asps` and `stack` compare
  across installations.
- Digests are of this CVM release's canonical printing; a different release
  may print differently, which `version` discloses.
- `asps` says which ASPs ran, not which event each digest belongs to;
  attribution is the evidence type's, whose integrity a verifier checks by
  recomputing `eval`.

## 11. Order of work

1. Clone `ku-sldg/copland-spec` into the workspace (only the 0.6.0 opam
   tarball is present); add `PROV`, its `eval`/`events`/`et_size` arms, the
   two abstract digest functions, the built-in typing and duals, JSON and
   notation; build against the dependency chain (`rocq-copland-manifest-tools`,
   this repo).
2. CVM: `CVM_Config` additions and startup digests, the log (monad option),
   `do_asp` recording, `invoke_PROV`, the dispatcher's built-in fragment,
   the FFI port, the `bpar` log transport.
3. Proofs: the four cases and the completeness theorem.
4. Tests: a `PROV`-bearing term against asp-libs; the table of section 5 as
   cases; a `bpar` term with `PROV` after the join; `PROV -> t -> PROV -> !`.
5. asp-libs `prov_asps_appr`; tooling; pybb, including decision 5 for the
   protocol goldens and the four canonical input blobs of section 8a.
6. `cvm --canonical`. (The order-insensitive decoder in copland-spec is done:
   `fix/order-insensitive-decoders`, 2026-12-08; the canonical printer is in
   copland-spec `feature/prov`, `JSON_Canonical.v`, 2026-12-09.)
