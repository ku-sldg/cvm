"""End-to-end checks for the prov term (docs/prov_design.md).

Needs a built CVM and the asp-libs release binaries.  Run:
    python3 -I test/prov_term.py

One real CVM run per case:
  1. prov (hashfile) yields the six stack slots and a (meas hashfile) < hashfile
     pair, with no prov:* typing in the caller's session;
  2. prov:self is the sha256 of the CVM binary; prov:asp hashfile equals
     hashfile's own digest of the same file; prov:version decodes to the release;
  3. a repeated ASP is measured once per occurrence; nested prov collapses;
  4. the input digests are deterministic, invariant under session key order,
     and track the term and the initial evidence;
  5. a prov block over an unregistered ASP fails Unavailable, as the bare ASP would;
  6. the caller may repeat a built-in entry verbatim but not retype it;
  7. cvm --canonical prints the four inputs, each with its digest, the prov:input slots;
  8. bpar: a block over both branches, and a block inside the subprocess branch,
     each measured by the CVM that runs it;
  9. @q[prov t] and prov (@q[t]) against a second place served by cvm-mcp's
     am_place.py (skipped if pyzmq is missing).
"""
import base64, hashlib, json, os, subprocess, sys, tempfile

WS = os.path.expanduser("~/Claude_workspace")
CVM = os.environ.get("CVM_BINARY", f"{WS}/cvm/_build/default/theories/cvm")
ASP_BIN = os.environ.get("ASP_BIN", f"{WS}/asp-libs/target/release")
HASHFILE = f"{ASP_BIN}/hashfile"
TMP = tempfile.mkdtemp(prefix="prov_test_")

EXT_NONE = {"FWD": {"FWD": "EXTEND", "_BODY": 1, "EvInSig": "NONE"}, "ATTRS": []}
REPL = {"FWD": {"FWD": "REPLACE", "_BODY": 1}, "ATTRS": []}
MANIFEST = {"ASPS": ["hashfile"], "ASP_FS_MAP": {}, "POLICY": []}
MT = [{"RawEv": []}, {"EvidenceT_CONSTRUCTOR": "mt_evt"}]


def session(types, comps=None, order=None):
    s = {"Session_Plc": "P0", "Plc_Mapping": {}, "PubKey_Mapping": {},
         "Session_Context": {"ASP_Types": types, "ASP_Comps": comps or {}}}
    if order:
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


def prov(t):
    return {"TERM_CONSTRUCTOR": "prov", "TERM_BODY": t}


def hashfile(path=HASHFILE):
    return aspc("hashfile", {"filepath": path, "env_var": ""})


def att(q, t):
    return {"TERM_CONSTRUCTOR": "att", "TERM_BODY": [q, t]}


def bpar(path, a, b):
    return {"TERM_CONSTRUCTOR": "bpar", "TERM_BODY": [path, a, b]}


def invoke(sess, term, manifest=MANIFEST, evidence=MT, extra=()):
    req = {"TYPE": "REQUEST", "ACTION": "RUN", "ATTESTATION_SESSION": sess, "REQ_PLC": "P0",
           "EVIDENCE": evidence, "TERM": term}
    mp, rp = f"{TMP}/manifest.json", f"{TMP}/request.json"
    json.dump(manifest, open(mp, "w")); json.dump(req, open(rp, "w"))
    return subprocess.run([CVM, "--manifest_file", mp, "--req_file", rp, "--asp_bin", ASP_BIN,
                           "--log_level", "Info", *extra], capture_output=True, text=True,
                          stdin=subprocess.DEVNULL, timeout=120)


def run(sess, term, manifest=MANIFEST, evidence=MT, extra=()):
    p = invoke(sess, term, manifest, evidence, extra)
    out = p.stdout.strip().splitlines()
    if p.returncode != 0 or not out or not out[-1].startswith("{"):
        return None, None, (p.stderr.strip() or p.stdout.strip())
    resp = json.loads(out[-1])
    if not resp.get("SUCCESS"):
        return None, None, out[-1]
    return resp["PAYLOAD"][0]["RawEv"], resp["PAYLOAD"][1], p.stderr.strip()


def sha_b64(b):
    return base64.b64encode(hashlib.sha256(b).digest()).decode()


def asp_ids(et, acc=None):
    """ASP ids in an EvidenceT, outermost first."""
    acc = [] if acc is None else acc
    if isinstance(et, dict):
        if et.get("EvidenceT_CONSTRUCTOR") == "asp_evt":
            body = et["EvidenceT_BODY"]
            acc.append((body[1]["ASP_ID"], body[1]["ASP_ARGS"]))
            asp_ids(body[2], acc)
        elif et.get("EvidenceT_CONSTRUCTOR") == "split_evt":
            for b in et["EvidenceT_BODY"]:
                asp_ids(b, acc)
    return acc


failures = []


def check(cond, msg):
    print(("OK  " if cond else "BAD ") + msg)
    if not cond:
        failures.append(msg)


types = {"hashfile": EXT_NONE}
cvm_sha = sha_b64(open(CVM, "rb").read())
hf_sha = sha_b64(open(HASHFILE, "rb").read())

# --- 1, 2: prov (hashfile) -------------------------------------------------
rawev, et, err = run(session(types), prov(hashfile()))
check(rawev is not None, f"prov (hashfile) runs with no prov:* typing supplied ({err[:200] if rawev is None else ''})")
if rawev:
    check(len(rawev) == 8, f"RawEv has 8 slots: six stack, meas, hashfile (got {len(rawev)})")
    self_, ver, in_man, in_sess, in_term, in_ev, meas, hf = rawev
    check(self_ == cvm_sha, "prov:self == sha256(cvm binary)")
    check(meas == hf == hf_sha, "prov:asp hashfile == hashfile's digest of itself == sha256(hashfile)")
    check(base64.b64decode(ver).decode() == "0.6.0", f"prov:version decodes to the release ({base64.b64decode(ver)!r})")
    check(all(len(x) == 44 for x in (in_ev, in_term, in_sess, in_man)), "input digests are 44-char base64")
    ids = asp_ids(et)
    check([i for i, _ in ids][6:] == ["prov:asp", "hashfile"] and ids[6][1] == {"asp": "hashfile"},
          f"type: the stack, then (meas hashfile) beside hashfile, args name the target ({ids[6:]})")
    check([i for i, _ in ids].count("prov:input") == 4, "type: four prov:input nodes")

    # --- 3: repetition and nesting ------------------------------------------
    r2, et2, e2 = run(session(types), prov(lseq(hashfile(), hashfile(CVM))))
    check(r2 is not None and len(r2) == 10, f"two occurrences give two pairs (10 slots, got {None if r2 is None else len(r2)})")
    if r2:
        check(r2[6] == hf_sha and r2[7] == cvm_sha and r2[8] == hf_sha and r2[9] == hf_sha,
              "each occurrence has its own measurement beside it")
    r3, _, _ = run(session(types), prov(prov(hashfile())))
    check(r3 is not None and len(r3) == 8 and r3[6] == meas, "nested prov collapses to one block")
    r4, _, _ = run(session(types), lseq(prov(hashfile()), hashfile()))
    check(r4 is not None and len(r4) == 9 and r4[0] == hf_sha, "an ASP outside the block is not measured")

    # --- 4: input digests ---------------------------------------------------
    rb, _, _ = run(session(types), prov(hashfile()))
    check(rb is not None and rb[2:6] == [in_man, in_sess, in_term, in_ev], "input digests deterministic across runs")
    reordered = session(types, order=["Session_Context", "PubKey_Mapping", "Plc_Mapping", "Session_Plc"])
    reordered["Session_Context"] = {"ASP_Comps": {}, "ASP_Types": types}
    rc, _, _ = run(reordered, prov(hashfile()))
    check(rc is not None and rc[2:6] == [in_man, in_sess, in_term, in_ev], "input digests invariant under session key order")
    rd, _, _ = run(session(types), prov(hashfile(CVM)))
    check(rd is not None and rd[4] != in_term and rd[3] == in_sess, "term digest tracks the term as written")
    nonce_ev = [{"RawEv": ["AAAA"]}, {"EvidenceT_CONSTRUCTOR": "nonce_evt", "EvidenceT_BODY": 7}]
    re_, _, ee = run(session(types), prov(hashfile()), evidence=nonce_ev)
    check(re_ is not None and re_[5] != in_ev and re_[4] == in_term, f"evidence digest tracks the initial evidence ({ee[:120] if re_ is None else ''})")

# --- 5: failure parity --------------------------------------------------
_, _, e_bare = run(session(dict(types, nonesuch=EXT_NONE)), aspc("nonesuch", {}))
_, _, e_prov = run(session(dict(types, nonesuch=EXT_NONE)), prov(aspc("nonesuch", {})))
check("Unavailable" in e_bare and e_prov == e_bare, f"prov over an unregistered ASP fails exactly as the bare ASP ({e_prov[:100]})")
r, _, e = run(session(types), prov(hashfile()), manifest=dict(MANIFEST, ASPS=["hashfile", "prov:asp", "prov:self"]))
check(r is not None and len(r) == 8, f"a manifest listing prov:* ids is accepted ({e[:100] if r is None else ''})")
r, _, e = run(session(types), aspc("prov:input", {"input": "policy"}))
check(r is None and "unknown input 'policy'" in e, f"prov:input with an unknown input fails closed ({e[:100]})")
r, _, e = run(session(types), aspc("prov:nonesuch", {}))
check(r is None and "Unavailable" in e, f"an unknown prov: id fails closed ({e[:100]})")

# --- 6: conflict rules ------------------------------------------------------
r, _, e = run(session(dict(types, **{"prov:self": EXT_NONE}), {"prov:self": "goldenbytes_appr"}), prov(hashfile()))
check(r is not None, f"repeating a built-in entry verbatim is accepted ({e[:120] if r is None else ''})")
r, _, e = run(session(dict(types, **{"prov:self": REPL})), prov(hashfile()))
check(r is None and "type for 'prov:self' is fixed" in e, f"retyping prov:self is rejected ({e[:120]})")
r, _, e = run(session(types, {"prov:asp": "sig_appr"}), prov(hashfile()))
check(r is None and "appraisal dual for 'prov:asp' is fixed" in e, f"changing a prov dual is rejected ({e[:120]})")
r, _, e = run(session(dict(types, **{"prov:nonesuch": EXT_NONE})), prov(hashfile()))
check(r is None and "unknown prov id 'prov:nonesuch'" in e, f"typing an unserved prov id is rejected ({e[:120]})")

# --- 6b: bare prov:* ids in a term are served, never measured -------------------
r, _, e = run(session(types), aspc("prov:self", {}))
check(r is not None and r == [cvm_sha], f"a bare prov:self outside a block is served ({e[:100] if r is None else ''})")
r, _, e = run(session(types), prov(lseq(aspc("prov:version", {}), hashfile())))
check(r is not None and len(r) == 9 and r[8] == ver and r[6] == r[7] == hf_sha, f"a bare prov:version inside a block is not measured (6 + 1 + 2 slots, got {None if r is None else len(r)}) {e[:100] if r is None else ''}")

# --- 7: cvm --canonical ----------------------------------------------------
p = invoke(session(types), prov(hashfile()), extra=["--canonical"])
lines = p.stdout.strip().splitlines()
ORDER = ("manifest", "session", "term", "evidence")
canon = dict(zip(ORDER, lines[-8::2])) if p.returncode == 0 and len(lines) >= 8 else None
digests = dict(zip(ORDER, lines[-7::2])) if canon else None
check(canon is not None and all(json.loads(v) is not None for v in canon.values()),
      f"--canonical prints the four inputs, one JSON value per line, each followed by its digest ({(p.stderr or p.stdout)[:120] if canon is None else ''})")
if canon and rawev:
    check([sha_b64(canon[k].encode()) for k in ("evidence", "term", "session", "manifest")] == [in_ev, in_term, in_sess, in_man],
          "sha256 of each canonical input equals its prov:input slot")
    check([digests[k] for k in ("evidence", "term", "session", "manifest")] == [in_ev, in_term, in_sess, in_man],
          "the printed digests are the prov:input slots")
    check(json.loads(canon["term"]) == prov(hashfile()), "canonical term parses back to the term as written")
    check(list(json.loads(canon["session"]).keys()) == sorted(json.loads(canon["session"]).keys()), "canonical session keys are sorted")

# --- 8: bpar ----------------------------------------------------------------
cvm_bin = ["--cvm_binary", CVM]
r, et8, e = run(session(types), prov(bpar("both_paths", hashfile(), hashfile(CVM))), extra=cvm_bin)
# the stack sits beside the bpar, so both_paths hands each branch the (empty) evidence as written
check(r is not None and len(r) == 10, f"prov over a bpar measures both branches (6 + 2 + 2 = 10 slots, got {None if r is None else len(r)}) {e[:120] if r is None else ''}")
if r:
    check(r[6] == r[7] == hf_sha and r[8] == hf_sha and r[9] == cvm_sha, "each branch: its measurement beside its ASP, after the one stack")
r, _, e = run(session(types), bpar("both_paths", prov(hashfile()), prov(hashfile())), extra=cvm_bin)
check(r is not None and len(r) == 16, f"a block in each bpar branch gives two stacks (16 slots, got {None if r is None else len(r)}) {e[:120] if r is None else ''}")
if r:
    left, right = r[:8], r[8:]
    check(left[0] == right[0] == cvm_sha, "the subprocess reports the same prov:self as its parent")
    check(left[4] != right[4] and left[3] != right[3] and left[5] == right[5] and left[2] == right[2],
          "the subprocess digests the inputs it received: its branch term and the compiled session; evidence and manifest agree")

# --- 9: @q[prov t] -----------------------------------------------------------
try:
    import zmq  # noqa: F401
    have_zmq = True
except ImportError:
    have_zmq = False
if have_zmq:
    import time
    PORT = 8099
    place_manifest = f"{TMP}/manifest_p1.json"
    json.dump(MANIFEST, open(place_manifest, "w"))
    env = dict(os.environ, CVM_BINARY=CVM)
    place = subprocess.Popen([sys.executable, f"{WS}/cvm-mcp/am_place.py", "--port", str(PORT),
                              "--manifest", place_manifest, "--asp_bin", ASP_BIN, "--place", "P1"],
                             env=env, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    time.sleep(1.5)
    try:
        sess_q = session(types)
        sess_q["Plc_Mapping"] = {"P1": f"localhost:{PORT}"}
        r, et9, e = run(sess_q, att("P1", prov(hashfile())))
        check(r is not None and len(r) == 8, f"@P1[prov t]: q runs the elaborated block (8 slots, got {None if r is None else len(r)}) {e[:160] if r is None else ''}")
        if r:
            check(r[0] == cvm_sha and r[6] == r[7] == hf_sha, "q's prov:self and prov:asp are q's own binaries (same install here)")
            check(r[4] != in_term, "q digests the term it received, the core subterm")
        r, _, e = run(sess_q, prov(att("P1", hashfile())))
        check(r is not None and len(r) == 8, f"prov (@P1[t]): stack here, measurement at q (8 slots, got {None if r is None else len(r)}) {e[:160] if r is None else ''}")
        if r:
            check(r[6] == hf_sha and r[0] == cvm_sha, "measure recursed into the att: q measured hashfile")
    finally:
        place.terminate()
        try:
            place.wait(timeout=3)
        except subprocess.TimeoutExpired:
            place.kill()
else:
    print("SKIP @q cases: pyzmq not installed")

print("\nPASS" if not failures else f"\nFAIL ({len(failures)}): " + "; ".join(failures))
sys.exit(0 if not failures else 1)
