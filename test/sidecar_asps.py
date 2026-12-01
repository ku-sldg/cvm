"""Tests for the CVM side-car ASPs (docs/self_certification_plan.md, phase 2).

Needs a built CVM (_build/default/theories/cvm) and asp-libs release
binaries.  Run:  python3 -I test/sidecar_asps.py

Checks, with one real CVM run per case:
  1. all five side-car ASPs run with NO cvm:* typing in the caller's session
     (the built-in fragment types them);
  2. cvm:hashfile and cvm:self agree with asp-libs hashfile and with an
     independent sha256 of the CVM binary;
  3. cvm:hashbytes agrees with asp-libs hashevidence and with an independent
     sha256 over the decoded evidence (bseq both_paths, same input);
  4. cvm:version decodes to the release string;
  5. cvm:input digests are deterministic across runs and invariant under
     session key reordering (canonical form), and change when the term does;
  6. a caller may repeat a built-in type verbatim, but a differing type or a
     different dual for a cvm:* id is rejected before anything runs.
"""
import base64, hashlib, json, os, subprocess, sys, tempfile

WS = os.path.expanduser("~/Claude_workspace")
CVM = os.environ.get("CVM_BINARY", f"{WS}/cvm/_build/default/theories/cvm")
ASP_BIN = os.environ.get("ASP_BIN", f"{WS}/asp-libs/target/release")
TMP = tempfile.mkdtemp(prefix="sidecar_test_")

EXT_NONE = {"FWD": {"FWD": "EXTEND", "_BODY": 1, "EvInSig": "NONE"}, "ATTRS": []}
EXT_ALL = {"FWD": {"FWD": "EXTEND", "_BODY": 1, "EvInSig": "ALL"}, "ATTRS": []}
REPL = {"FWD": {"FWD": "REPLACE", "_BODY": 1}, "ATTRS": []}
MANIFEST = {"ASPS": ["hashfile", "hashevidence"], "ASP_FS_MAP": {}, "POLICY": []}


def session(types, comps=None, order=None):
    s = {"Session_Plc": "P0", "Plc_Mapping": {}, "PubKey_Mapping": {},
         "Session_Context": {"ASP_Types": types, "ASP_Comps": comps or {}}}
    if order:  # reorder top-level keys to test canonicalisation
        s = {k: s[k] for k in order}
    return s


def aspc(aid, args):
    return {"TERM_CONSTRUCTOR": "asp", "TERM_BODY": {"ASP_CONSTRUCTOR": "ASPC",
            "ASP_BODY": {"ASP_ID": aid, "ASP_ARGS": args}}}


def lseq(*ts):
    t = ts[-1]
    for s in reversed(ts[:-1]):
        t = {"TERM_CONSTRUCTOR": "lseq", "TERM_BODY": [s, t]}
    return t


def bseq(path, a, b):
    return {"TERM_CONSTRUCTOR": "bseq", "TERM_BODY": [path, a, b]}


def run(sess, term, manifest=MANIFEST):
    req = {"TYPE": "REQUEST", "ACTION": "RUN", "ATTESTATION_SESSION": sess, "REQ_PLC": "P0",
           "EVIDENCE": [{"RawEv": []}, {"EvidenceT_CONSTRUCTOR": "mt_evt"}], "TERM": term}
    mp, rp = f"{TMP}/manifest.json", f"{TMP}/request.json"
    json.dump(manifest, open(mp, "w")); json.dump(req, open(rp, "w"))
    p = subprocess.run([CVM, "--manifest_file", mp, "--req_file", rp, "--asp_bin", ASP_BIN,
                        "--log_level", "Info"], capture_output=True, text=True,
                       stdin=subprocess.DEVNULL, timeout=120)
    out = p.stdout.strip().splitlines()
    if p.returncode != 0 or not out or not out[-1].startswith("{"):
        return None, (p.stderr.strip() or p.stdout.strip())
    resp = json.loads(out[-1])
    if not resp.get("SUCCESS"):
        return None, out[-1]
    return resp["PAYLOAD"][0]["RawEv"], p.stderr.strip()


def sha_b64(b):
    return base64.b64encode(hashlib.sha256(b).digest()).decode()


failures = []


def check(cond, msg):
    print(("OK  " if cond else "BAD ") + msg)
    if not cond:
        failures.append(msg)


# --- 1-4: the five ASPs in one term, no cvm:* typing supplied -------------
base_types = {"hashfile": EXT_NONE, "hashevidence": EXT_ALL}
prefix = lseq(aspc("cvm:version", {}), aspc("cvm:self", {}),
              aspc("cvm:input", {"input": "manifest"}), aspc("cvm:input", {"input": "session"}),
              aspc("cvm:input", {"input": "term"}), aspc("cvm:hashfile", {"filepath": CVM}),
              aspc("hashfile", {"filepath": CVM, "env_var": ""}))
term = lseq(prefix, bseq("both_paths", aspc("cvm:hashbytes", {}), aspc("hashevidence", {})))
rawev, err = run(session(base_types), term)
check(rawev is not None, f"run with all five side-car ASPs succeeds ({err[:200] if rawev is None else ''})")
if rawev:
    check(len(rawev) == 16, f"RawEv has 16 slots (got {len(rawev)})")
    hb, E, he, E2 = rawev[0], rawev[1:8], rawev[8], rawev[9:16]
    hf_ext, hf_side, in_term, in_sess, in_man, self_, ver = E
    cvm_sha = sha_b64(open(CVM, "rb").read())
    check(hf_side == hf_ext == cvm_sha, "cvm:hashfile == hashfile == sha256(cvm)")
    check(self_ == cvm_sha, "cvm:self == sha256(cvm binary)")
    check(base64.b64decode(ver).decode() == "0.6.0", f"cvm:version decodes to release ({base64.b64decode(ver)!r})")
    check(E == E2, "both bseq branches saw the same input evidence")
    want_hb = sha_b64(b"".join(base64.b64decode(x) for x in E))
    check(hb == he == want_hb, "cvm:hashbytes == hashevidence == sha256(decoded evidence)")
    check(all(len(x) == 44 for x in (in_man, in_sess, in_term)), "cvm:input digests are 44-char base64")

    # --- 5: canonical form ---------------------------------------------------
    rawev_b, _ = run(session(base_types), term)
    check(rawev_b is not None and rawev_b[1:8][2:5] == [in_term, in_sess, in_man], "cvm:input digests deterministic across runs")
    reordered = session(base_types, order=["Session_Context", "PubKey_Mapping", "Plc_Mapping", "Session_Plc"])
    reordered["Session_Context"] = {"ASP_Comps": {}, "ASP_Types": {"hashevidence": EXT_ALL, "hashfile": EXT_NONE}}
    rawev_c, err_c = run(reordered, term)
    check(rawev_c is not None and rawev_c[1:8][3] == in_sess, "cvm:input session digest invariant under key reordering")
    check(rawev_c is not None and rawev_c[1:8][2] == in_term and rawev_c[1:8][4] == in_man, "term and manifest digests unchanged by session reordering")
    term2 = lseq(prefix, bseq("both_paths", aspc("hashevidence", {}), aspc("cvm:hashbytes", {})))
    rawev_d, _ = run(session(base_types), term2)
    check(rawev_d is not None and rawev_d[1:8][2] != in_term and rawev_d[1:8][3] == in_sess, "term digest changes with the term; session digest does not")
    check(sha_b64(E[0].encode()) != in_man, "sanity: cvm:input is not a hash of a RawEv slot")

# --- 6: conflict rules ------------------------------------------------------
same = dict(base_types, **{"cvm:hashfile": EXT_NONE})
r, e = run(session(same, {"cvm:hashfile": "goldenbytes_appr"}), aspc("cvm:hashfile", {"filepath": CVM}))
check(r is not None, f"caller repeating the built-in type and dual verbatim is accepted ({e[:120] if r is None else ''})")
r, e = run(session(dict(base_types, **{"cvm:hashfile": REPL})), aspc("cvm:hashfile", {"filepath": CVM}))
check(r is None and "retypes side-car ASP 'cvm:hashfile'" in e, f"retyping cvm:hashfile is rejected ({e[:120]})")
r, e = run(session(base_types, {"cvm:self": "sig_appr"}), aspc("cvm:self", {}))
check(r is None and "appraisal dual of side-car ASP 'cvm:self'" in e, f"changing a side-car dual is rejected ({e[:120]})")
r, e = run(session(dict(base_types, **{"cvm:nonesuch": EXT_NONE})), aspc("cvm:self", {}))
check(r is None and "unknown side-car ASP 'cvm:nonesuch'" in e, f"typing an unknown cvm: id is rejected ({e[:120]})")
r, e = run(session(base_types), aspc("cvm:nonesuch", {}))
check(r is None and "Unavailable" in e, f"running an unknown cvm: id fails closed ({e[:120]})")
r, e = run(session(base_types), aspc("cvm:input", {"input": "policy"}))
check(r is None and "unknown input 'policy'" in e, f"cvm:input with an unknown input fails closed ({e[:120]})")

print("\nPASS" if not failures else f"\nFAIL ({len(failures)}): " + "; ".join(failures))
sys.exit(0 if not failures else 1)
