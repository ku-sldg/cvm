# CVM self-certification: side-car protocols and side-car ASPs

**Status: phases 1–4 implemented 2026-12-01 (section 11); phase 5 items remain.**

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

## 5. The hybrid: two actions, one branch

A verifier asks two different questions. *What is this platform's stack?*
needs a digest of every ASP binary, rarely. *Did this run use that stack
and these inputs?* must be answered for every run, and is only convincing
when measuring and running happen in the same process. The design serves
each with its own action, sharing one six-slot **certification branch**:

```
BRANCH  (execution order)  cvm:version, cvm:self, cvm:input manifest,
                           cvm:input session, cvm:input term, cvm:stack
        RawEv, outermost first:
        [ stack, in:term, in:session, in:manifest, self, version ]
```

- **`SELFCERT`** runs `lseq (lseq DETAIL BRANCH) SIG` and executes nothing
  of the caller's. `DETAIL` is one `cvm:hashfile` per manifest ASP, executed
  in descending id order so the digests land ascending in RawEv, preceded
  by `cvm:hashfile` over `--cvm_binary` when given (so a reader can compare
  the binary spawned for `bpar` with `cvm:self`). The caller's term is only
  digested. Initial evidence is ignored: the package is a pure function of
  the installation and inputs.
- **`RUN_CERTIFIED`** runs `lseq (bseq right_path BRANCH T) SIG`: the
  branch receives empty evidence, T receives the request's evidence, one
  signature covers both. T is never inspected or edited; its evidence is
  byte for byte what a plain `RUN` returns.
- **`cvm:stack`** (sixth side-car ASP, argless) resolves the manifest's
  `asps` exactly as the dispatcher does (`resolve_asp_location`, shared),
  hashes each binary, and emits sha256 over the digests in ascending id
  order. It appears in both actions, so a certified run links to a
  `SELFCERT` package by one digest equality, and a reader can recompute it
  from the detailed package's per-ASP slots.

The glue is six equalities between a run's branch and a blessed `SELFCERT`
package: version, self, stack, and the three input digests. All CVM
digests, compared digest to digest or judged by `goldenbytes_appr` with
the blessed slots injected as goldens.

Side-car ASPs are ordinary ASPs, so a caller may still place `cvm:self` or
`cvm:stack` in any `RUN` term of its own. That is a measurement, not the
certified path: only the CVM-built wrapper digests exactly the caller's
term and has a shape fixed by the release.

## 6. External interface

- **Actions** `SELFCERT` and `RUN_CERTIFIED`, beside `RUN`. The body is a
  `ProtocolRunRequest`; the client changes one string. A CVM without the
  feature answers "Invalid request action", so asking an old release for
  certification fails closed rather than silently returning a plain run.
  The strings are defined in the CVM (`Sidecar.v`); moving them to
  copland-spec, and documenting the `cvm:` reservation for rust-am-lib,
  is a follow-up once the design settles.
- **Response** `CertifiedRunResponse` (CVM-local record, `AM_Handler.v`):

  ```json
  {"TYPE": "RESPONSE", "ACTION": "RUN_CERTIFIED", "SUCCESS": true,
   "PAYLOAD":  [whole RawEv, whole EvidenceT],
   "CERT":     [branch slots, branch EvidenceT],
   "PROTOCOL": [T's slots, T's EvidenceT]}
  ```

  All three are `Evidence`. `PAYLOAD` is what ran and was signed; a
  verifier checks the signature there. `CERT` and `PROTOCOL` are cut from
  it inside the CVM with `et_size` and `peel_n_rawev`, the functions
  `Verification.v` has lemmas about, so no client counts slots. Neither
  view carries the signature or the split: they are conveniences, and
  `CERT ++ PROTOCOL` equals `PAYLOAD` after slot 0. For `SELFCERT`,
  `PROTOCOL` is empty evidence and `CERT` is everything under the
  signature. A plain `RUN` returns `ProtocolRunResponse` unchanged, with no
  `CERT` key. Old clients parse `SUCCESS` and `PAYLOAD` and ignore the rest.
- **`--sidecar_catalog`** prints the release version, the side-car ASPs
  with types and duals, the two actions, the branch's execution order and
  the RawEv layout, as JSON. It needs no manifest.
- Subprocess CVMs (`--stdin`, bpar branches) run subterms and never wrap.
- `sig` must be in the manifest and typed in the session; both actions sign.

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
3. **Protocol and interface** (landed): `cvm:stack`; `sidecar_branch_term`,
   `selfcert_term`, `certified_term`; the `SELFCERT` and `RUN_CERTIFIED`
   actions with `CertifiedRunResponse` and the CVM-side split;
   `--sidecar_catalog`. (`--self_certify` dropped: every client builds
   request JSON, so the action suffices.)
4. **pybb and the ledger**: every run request becomes `RUN_CERTIFIED`;
   `measure stack` and config bundles become `SELFCERT`; the five `claim:`
   files, the fixed-point term generation and `stack_files` are retired;
   readers take `CERT`/`PROTOCOL` from the response instead of stepping
   over a prefix; goldens for a run's branch come from the blessed
   `SELFCERT` package; ledger plan section T records the schema changes;
   cvm-mcp gets a "Self-certify" action and shows the catalog.
5. **Later**: side-car `sig` via libcrypto or a TPM; side-car appraisal
   duals; a `cvm:env` ASP for environment variables that ASP args name;
   `session_config_decompiler` stripping `cvm:` entries so a remote
   certified run digests the same session the local caller sent; the
   verified check in copland-evidence-tools that `CERT ++ PROTOCOL`
   recomposes `PAYLOAD`; moving the action strings to copland-spec.

## 9. Decisions

1. *2026-12-01, revised the same day:* the hybrid of section 5. A
   separate `SELFCERT` alone was weaker than pybb's in-run claim branch
   (two processes, two moments), so nesting moved into phase 3 as
   `RUN_CERTIFIED`, opt-in by action. A plain `RUN` is unchanged.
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
6. *2026-12-01:* the CVM builds the wrapper term, never the client. The
   branch then digests exactly the caller's term and has a release-fixed
   shape; a distinct action fails closed on older CVMs.
7. *2026-12-01:* the response carries `PAYLOAD` plus the `CERT` and
   `PROTOCOL` views, split inside the CVM. Alternatives weighed: a
   client-side splitter (per-language, unverified, breaks on a new slot)
   and two independently signed packages (nothing pairs them). Cost
   accepted: T's evidence appears twice; `PROTOCOL` can be dropped and
   documented as the suffix if size shows up.
8. *2026-12-01:* `SELFCERT` is a single chain (detail beneath the branch),
   not `bseq both_paths`, so `CERT` begins identically in both actions.
9. *2026-12-01:* `cvm:stack` measures the manifest's declared ASPs, not
   only those a term uses; a listed ASP without a binary fails closed.

## 10. Open questions

- *Resolved:* `cvm:self` is beside the stack digest, not inside it, so a
  CVM upgrade leaves the ASP fingerprint comparable.
- Build-time identity for `cvm:version`: `meta.yml` version alone, or a
  git describe injected at `dune build`? The former is reproducible from
  the opam package; the latter distinguishes development builds.
- Where the action strings live (CVM-local now; copland-spec later).
- The JSON decoder for constructor objects (`Term`, `ASP`, `EvidenceT`) is
  sensitive to key order: a term re-serialised with sorted keys fails with
  "Wrong number of arguments" (found 2026-12-01 while reproducing a
  certification from archived canonical JSON). Callers must send terms with
  the constructor key first; a key-order-insensitive decoder in RocqJSON /
  copland-spec would remove the trap and is a phase 5 item.
- Shared libraries an ASP loads at run time are not measured
  (`libSystem`, OpenSSL for `sig` on macOS). Options: measure resolved
  dependencies per platform, or require statically linked ASP builds in
  asp-libs. Recorded as a limit.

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
- 2026-12-01: **phase 3 landed.** `cvm:stack` and `resolve_asp_location`
  (now also used by the external dispatcher path); `sidecar_branch_term`,
  `selfcert_term`, `certified_term`; `handle_certified` with
  `split_selfcert`/`split_certified_run` and `CertifiedRunResponse`;
  `--sidecar_catalog`. `test/sidecar_certified.py` (31 checks) passes:
  catalog; SELFCERT CERT = six-slot branch then per-ASP digests ascending
  then `--cvm_binary`, each equal to an independent sha256, `cvm:stack` =
  sha256 of the ascending digests, `PAYLOAD = [sig] ++ CERT`; RUN_CERTIFIED
  `PROTOCOL` equals a plain `RUN` byte for byte, its six slots equal the
  SELFCERT prefix, `PAYLOAD = [sig] ++ CERT ++ PROTOCOL` with type
  `asp_evt sig (split_evt …)`, and OpenSSL verifies the outer signature
  over `CERT ++ PROTOCOL` with the asp-libs public key; plain `RUN`
  unchanged; manifest ASP without a binary and manifest without `sig` fail
  closed. Regression: phase 2 tests pass; the cvm-mcp `bpar_dual_hashfile`
  protocol runs as `RUN` (3 slots) and `RUN_CERTIFIED` (10 slots).
- 2026-12-01: **phase 4 landed in pybb** (ledger plan section T): every run
  `RUN_CERTIFIED` by policy; `cert` bundles via `SELFCERT`, keyed by the
  package's sha256 (no nonce); `CERT`/`PROTOCOL` re-cut from the archived
  `PAYLOAD`; the live appraisal judges the six slots with goldens from the
  blessed and registered cert bundles. Two findings for this doc: (1)
  `cvm:stack` is per manifest, so a caller whose manifests differ per
  protocol gets a stack digest per protocol and must bless per protocol;
  (2) a certified run of a term that ends in its own `SIG` yields two
  `sig_appr` verdicts (outer and inner), which readers should expect.
