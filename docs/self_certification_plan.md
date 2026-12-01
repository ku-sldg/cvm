# CVM self-certification: side-car protocols and side-car ASPs

**Status: phases 1 and 2 implemented 2026-12-01 (section 11); phase 3 next.**

## 1. Goal

Let a CVM release certify its own inputs and tool stack with evidence
produced by the CVM itself, under the same semantics as any other
Copland run:

- **static inputs** — the Session Config (`Attestation_Session`: place,
  place and key maps, the `GlobalContext` of ASP types and duals), the
  Copland term, the manifest (`asps`, `ASP_Mapping`, policy);
- **external dependencies** — the ASP binaries the manifest names, resolved
  exactly as the dispatcher resolves them, and the CVM executable itself.

The verification story stays as it is: no new theorem, no changed
statement, no new axiom that a proof depends on.

### Non-goals (for now)

- A root of trust. Self-certification gives *drift detection and
  provenance*: a stack that measures itself can lie consistently. A
  TPM-backed `sig` is the layer for that, and is unchanged by this work.
- Changing what a `RUN` request returns. Nesting self-certification
  evidence into a run's evidence is phase 5, opt-in.
- Side-car cryptography beyond hashing. Signing stays with the external
  `sig` ASP, whose binary is itself in the measured set.

## 2. Why the CVM and not the caller

`pybb` (ledger plan sections P and Q) already fingerprints the stack and the
run's inputs by writing canonical copies to files and pointing `hashfile`
at them. Section Q lists what that leaves to trust in the caller:

| gap (Q.1) | self-certification closes it by |
|---|---|
| the caller enumerates the stack | membership is the manifest's `asps`; paths come from the dispatcher's own resolution (`ASP_Mapping`, else `asp_bin/<id>`) |
| the measured path need not be the executed path | same function resolves both |
| the request handoff: `hashfile` measures files the caller wrote, not what the CVM parsed | the CVM digests its own parsed structures (`cvm:input`) |
| the CVM binary is measured at a path the caller names | `cvm:self` locates the running executable through the OS |

What stays with the caller: which expectations (goldens) to compare
against, and the appraisal. Those are already CVM-judged on the ledger.

## 3. The verification boundary

`Verification.v` imports `Impl`, `St`, `Monad`, `Cvm_Axioms` only. Its
theorems (determinism, well-formedness, evidence typing,
`cvm_trace_respects_events`) quantify over an arbitrary `Session_Config`
whose `asp_cb : ASP_PARAMS -> RawEv -> Result RawEv DispatcherErrors` is
never unfolded. Everything that touches the outside world is below that
line:

- `Session_Config_Compiler.v` builds `asp_cb` (`generate_ASP_dispatcher'`):
  unverified glue, not imported by any proof;
- `IO_Axioms.v` declares `Admitted` primitives realised by
  `stubs/IO_Axioms.cml`;
- `stubs/FFI/*` is CakeML over C.

Two consequences shape the design:

1. **A side-car ASP is another arm of the dispatcher.** "Ids with the
   prefix `cvm:` are served by inline code" is a change to
   `Session_Config_Compiler.v` and new stubs. No proof sees it. The
   `bundle_asp` typing discipline (EXTEND/REPLACE sizes) applies to
   side-car ASPs exactly as to external ones.
2. **A side-car protocol is an ordinary `Term`.** It runs through
   `build_cvm`, so determinism, well-formedness and the events theorem hold
   for it with no new work. Because the term is a Rocq definition compiled
   into the binary, "each release ships a fixed collection" is a property
   of the build, not a deployment convention.

## 4. Side-car ASPs

All ids carry the reserved prefix `cvm:`. The dispatcher serves them before
consulting the manifest, so they need no `asps` entry and no file under
`asp_bin`. Their evidence types and appraisal duals come from a fixed
built-in `GlobalContext` fragment (`sidecar_asp_types`,
`sidecar_asp_comps`) that `session_config_compiler` prepends to every
session's context after stripping any `cvm:` entries the caller sent.

**Conflict rule** (`check_sidecar_context`, run by `handle_AM_request`
before anything executes): a caller may repeat a built-in entry verbatim,
but a `cvm:` id typed differently, given a different dual, or unknown to
this release rejects the request. Subprocess CVMs for `bpar` branches
receive the merged context and pass the check, since it equals their own
built-ins. Across CVMs the prefix is a convention until copland-spec and
rust-am-lib document it (phase 3 follow-up).

| id | evidence | type | implementation |
|---|---|---|---|
| `cvm:hashfile` | sha256 of the file at `filepath` (absolute) | EXTEND 1 | CakeML over a vendored `sha256.c`, read in chunks |
| `cvm:hashbytes` | sha256 over the incoming RawEv, concatenated in order (as `hashevidence`) | EXTEND 1 | same FFI |
| `cvm:input` | sha256 of the CVM's own serialisation of one parsed input: `manifest`, `session` or `term` (arg `input`; policy is part of the manifest) | EXTEND 1 | Rocq: `to_string (canonical_json (to_JSON x))` from the dispatcher closure and the request term; hashing by FFI |
| `cvm:self` | sha256 of the running executable | EXTEND 1 | FFI: `/proc/self/exe` on Linux, `_NSGetExecutablePath` on macOS |
| `cvm:version` | the release string (`CVM_VERSION` in `Sidecar.v`, kept in step with `meta.yml`), base64 like every slot | EXTEND 1 | Rocq constant |

Digests are emitted base64-encoded, 32 bytes, the asp-libs convention, so
`goldenbytes_appr` and the summarizer treat them like any `hashfile`
slot. Appraisal duals: in phase 2 each side-car ASP maps to the existing
external `goldenbytes_appr` via the built-in fragment's `ASP_Comps`; a
side-car `cvm:goldenbytes_appr` is phase 5.

Errors (missing file, unreadable executable, unknown `input`) surface as
`dispatch_error (Runtime msg)`, failing the run closed.

## 5. The self-certification protocol

Generated inside the CVM from what it parsed, in `Sidecar.v`:

```
self_cert_term (conf : AM_Manager_Config) (ats : Attestation_Session) (t : Term) : Term :=
  lseq
    (bseq both_paths
       (lseq (asp cvm:version)
       (lseq (asp cvm:self)
       (lseq (asp cvm:input manifest)
       (lseq (asp cvm:input session)
             (asp cvm:input term)))))
       (lseq (cvm:hashfile a_1) (lseq … (cvm:hashfile a_n)) (asp cvm:hashbytes)))
    SIG
```

`a_1 … a_n` are the manifest's `asps` sorted by id (codepoint order), each
resolved to a path the way the dispatcher resolves it. `cvm:hashbytes`
folds the ASP digests into one stack fingerprint comparable across
installations whose binaries are byte-identical; the per-ASP digests stay
beside it. `SIG` is the external signer. RawEv, outermost first:

```
[ sig, version, self, h_manifest, h_session, h_term, h_a1 … h_an, H_asps ]
```

The exact shape (nesting of the `bseq`, whether `cvm:self` joins the fold)
is settled in phase 3 against the summarizer; the invariant is that every
slot is a CVM digest and the caller never recomputes one.

## 6. External interface

- **Request action `SELFCERT`**, beside `RUN`, `NEGOTIATE`, `APPSUMM`. The
  request body is a `ProtocolRunRequest`; its term is the term being
  certified (the one a following `RUN` would carry), its evidence is the
  initial evidence for the side-car protocol (normally empty). The response
  is an ordinary `ProtocolRunResponse`, so the summarizer, pybb's readers
  and the dashboard parse it unchanged. The action string is defined in
  the CVM (`AM_Handler.v`) to avoid a copland-spec release for the spike;
  moving it to `Interface_String_Vars.v` is a one-line follow-up.
- **CLI flag `--self_certify`**: same as the action, for callers that
  drive the CVM by command line.
- **Catalog**: `--sidecar_catalog` prints the release's side-car ASP ids,
  their types and the self-certification term shape as JSON, so a caller
  can record what the release is able to certify.
- Subprocess CVMs (`--stdin`, bpar branches) never self-certify; the
  parent did.

## 7. Canonical form

`cvm:input` hashes the CVM's own JSON printer output
(`RocqJSON.JSON_to_string`) of the parsed structure. That printer is
deterministic given the parsed value, but two things make it a *CVM*
canonical form rather than a general one:

- map entries print in parse order (`jsonifiable_map_serial_json` keeps
  the list), so `session.json` files that differ only in key order digest
  differently;
- `JSON_to_string` does not escape string contents.

Implemented in phase 2 as `canonical_json` in `Sidecar.v`: object keys are
sorted (codepoint order, via an axiomatised string comparison realised in
CakeML) at every level; arrays keep their order. Applied in the side-car
path only, no change to RocqJSON. `cvm:input` digests compare only with
other `cvm:input` digests. Callers that want a config fingerprint obtain it by a `SELFCERT`
run over that config with empty evidence, never by reproducing the printer.

## 8. Phases

1. **Spike** (this branch): vendored sha256 FFI, `cvm:hashfile`, the
   dispatcher arm, a hand-written term that hashes the CVM's own binary and
   an ASP binary next to real `hashfile` over the same files. Pass: both
   digests agree, `dune build` succeeds, no file under `theories/` that a
   proof imports is modified except by import of the new module.
2. **Side-car set and typing**: `cvm:hashbytes`, `cvm:input`, `cvm:self`,
   `cvm:version`; the built-in `GlobalContext` fragment merged by
   `session_config_compiler`; sorted-map printing for `cvm:input`.
3. **Protocol and interface**: `self_cert_term`, the `SELFCERT` action,
   `--self_certify`, `--sidecar_catalog`; shape fixed against the
   summarizer; a release checklist item for the catalog.
4. **pybb and the ledger**: `measure stack` and config bundles become
   `SELFCERT` runs; the claim branch's five `hashfile` files are replaced
   by `cvm:input` and `cvm:self` slots; `stack_files` enumeration is
   retired; ledger plan section T records the schema changes; cvm-mcp gets
   a "Self-certify" action and shows the catalog.
5. **Later**: opt-in nesting of the self-cert branch into `RUN` evidence
   (left-most branch, `bseq right_path`, the shape pybb already steps
   over); side-car `sig` via libcrypto or a TPM; side-car appraisal duals;
   a `cvm:env` ASP for environment variables that ASP args name.

## 9. Decisions

1. *2026-12-01:* separate `SELFCERT` action first; nesting into `RUN` is
   opt-in and later. Reason: it keeps every existing reader correct and
   the request/response contract unchanged.
2. *2026-12-01:* hashing by a vendored public-domain `sha256.c` under
   `stubs/FFI`, not libcrypto. Reason: no new opam or system dependency;
   the crypto surface inside the CVM stays one function.
3. *2026-12-01:* the CVM's JSON printer, with sorted map keys, is the
   canonical form for `cvm:input`; callers compare CVM digest to CVM
   digest only.
4. *2026-12-01:* signing stays external (`sig`), measured as part of the
   stack.
5. *2026-12-01:* side-car ids are reserved by prefix `cvm:`; the
   dispatcher serves them before the manifest check, so a manifest cannot
   shadow one with a file.

## 10. Open questions

- Should `cvm:self` be inside the `cvm:hashbytes` fold (one fingerprint for
  the whole stack) or beside it (ASPs fingerprint independently of the CVM
  release)? Leaning beside: a CVM upgrade then leaves the ASP fingerprint
  comparable.
- Build-time identity for `cvm:version`: `meta.yml` version alone, or a
  git describe injected at `dune build`? The former is reproducible from
  the opam package; the latter distinguishes development builds.
- Where the action string lives (CVM-local vs copland-spec).

## 11. Spike log

- 2026-12-01: started on `fix/explicit-stdin-flag` (bpar work unmerged on
  `main`). Files: `theories/Sidecar_Axioms.v`, `theories/Sidecar.v`,
  `stubs/Sidecar_Axioms.cml`, `stubs/FFI/HashFFI.cml`,
  `stubs/FFI/hash_ffi.c`, `stubs/FFI/sha256.{c,h}`; one new arm in
  `Session_Config_Compiler.v`.
- 2026-12-01: **spike passed.** `dune build` clean (45 s from scratch,
  8 s incremental); only `Session_Config_Compiler.v` modified among
  existing files, which no proof imports. Test
  (`cvm:hashfile` and asp-libs `hashfile` over the CVM binary, `hashfile`
  and `sig`, in one `lseq` term): all six slots agree pairwise and with an
  independent sha256. Negative cases (missing file, relative path, missing
  `filepath`, unknown `cvm:` id) fail closed with `dispatch_error`.
  Observed: base64 digests land in RawEv identical to `hashfile`'s, so
  `goldenbytes_appr` needs no change for side-car slots.
- 2026-12-01: **phase 2 landed** (commit on `feature/sidecar-self-cert`).
  All five side-car ASPs; `canonical_json`; built-in typing fragment merged
  by `session_config_compiler` (which now takes the request term so
  `cvm:input term` can digest it); `check_sidecar_context` in
  `handle_AM_request`. FFI: `sha256_bytes`, `sha256_b64list`,
  `sha256_self` (`_NSGetExecutablePath` / `/proc/self/exe`), `b64_encode`.
  `test/sidecar_asps.py` (19 checks) passes: no `cvm:` typing needed from
  the caller; `cvm:hashfile` and `cvm:self` equal `hashfile` and sha256 of
  the binary; `cvm:hashbytes` equals `hashevidence` on the same input;
  `cvm:version` decodes to `0.6.0`; `cvm:input` deterministic, invariant
  under session key reordering, sensitive to the term; conflict rule
  accepts verbatim repeats and rejects retyping, re-dualing and unknown
  ids. Regression: the cvm-mcp `bpar_dual_hashfile` protocol (two
  subprocess CVMs) still runs. Dropped `policy` as a `cvm:input` choice: it
  is inside the manifest.
