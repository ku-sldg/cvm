"""Tests for SELFCERT and RUN_CERTIFIED (docs/self_certification_plan.md, phase 3).

Needs a built CVM and asp-libs release binaries.  Run:
    python3 -I test/sidecar_certified.py

Checks:
  1. --sidecar_catalog prints the release's six side-car ASPs and two actions.
  2. SELFCERT returns a CertifiedRunResponse whose CERT is the six-slot prefix
     followed by one cvm:hashfile per manifest ASP (ascending id) and the
     --cvm_binary; per-ASP digests match an independent sha256; cvm:stack
     equals sha256 over those digests; PROTOCOL is empty; PAYLOAD is
     [sig] ++ CERT under asp_evt sig.
  3. RUN_CERTIFIED: PROTOCOL equals a plain RUN of the same term byte for
     byte; CERT's six slots equal SELFCERT's prefix; PAYLOAD RawEv is
     [sig] ++ CERT ++ PROTOCOL with type asp_evt sig (split_evt cert prot);
     the signature verifies over CERT ++ PROTOCOL with the asp-libs public key.
  4. A plain RUN response carries no CERT key.
  5. A manifest naming an ASP with no binary makes SELFCERT fail closed.
"""
import base64, hashlib, json, os, shutil, subprocess, sys, tempfile

WS = os.path.expanduser("~/Claude_workspace")
CVM = os.environ.get("CVM_BINARY", f"{WS}/cvm/_build/default/theories/cvm")
ASP_BIN = os.environ.get("ASP_BIN", f"{WS}/asp-libs/target/release")
PUBKEY = f"{WS}/asp-libs/common_files/unsecure_pub_key_dont_use.pem"
TMP = tempfile.mkdtemp(prefix="sidecar_cert_")

EXT_NONE = {"FWD": {"FWD": "EXTEND", "_BODY": 1, "EvInSig": "NONE"}, "ATTRS": []}
EXT_ALL = {"FWD": {"FWD": "EXTEND", "_BODY": 1, "EvInSig": "ALL"}, "ATTRS": []}
SESSION = {"Session_Plc": "P0", "Plc_Mapping": {}, "PubKey_Mapping": {},
           "Session_Context": {"ASP_Types": {"hashfile": EXT_NONE, "sig": EXT_ALL}, "ASP_Comps": {}}}
MANIFEST = {"ASPS": ["sig", "hashfile"], "ASP_FS_MAP": {}, "POLICY": []}  # unsorted on purpose

f1, f2 = f"{TMP}/a.txt", f"{TMP}/b.txt"
open(f1, "w").write("alpha\n"); open(f2, "w").write("beta\n")


def aspc(aid, args):
    return {"TERM_CONSTRUCTOR": "asp", "TERM_BODY": {"ASP_CONSTRUCTOR": "ASPC",
            "ASP_BODY": {"ASP_ID": aid, "ASP_ARGS": args}}}


def lseq(a, b):
    return {"TERM_CONSTRUCTOR": "lseq", "TERM_BODY": [a, b]}


SIG = {"TERM_CONSTRUCTOR": "asp", "TERM_BODY": {"ASP_CONSTRUCTOR": "SIG"}}
T = lseq(lseq(aspc("hashfile", {"filepath": f1, "env_var": ""}), aspc("hashfile", {"filepath": f2, "env_var": ""})), SIG)
E0 = [{"RawEv": []}, {"EvidenceT_CONSTRUCTOR": "mt_evt"}]


def cvm(args, action=None, term=T, session=SESSION, manifest=MANIFEST, cvm_binary=True):
    cmd = [CVM] + args
    if action:
        req = {"TYPE": "REQUEST", "ACTION": action, "ATTESTATION_SESSION": session,
               "REQ_PLC": "P0", "EVIDENCE": E0, "TERM": term}
        mp, rp = f"{TMP}/manifest.json", f"{TMP}/request.json"
        json.dump(manifest, open(mp, "w")); json.dump(req, open(rp, "w"))
        cmd += ["--manifest_file", mp, "--req_file", rp, "--asp_bin", ASP_BIN, "--log_level", "Info"]
        if cvm_binary:
            cmd += ["--cvm_binary", CVM]
    p = subprocess.run(cmd, capture_output=True, text=True, stdin=subprocess.DEVNULL, timeout=120)
    out = p.stdout.strip().splitlines()
    last = out[-1] if out else ""
    if p.returncode != 0 or not last.startswith("{"):
        return None, (p.stderr.strip() or p.stdout.strip())
    return json.loads(last), p.stderr.strip()


def sha_b64(b):
    return base64.b64encode(hashlib.sha256(b).digest()).decode()


def d(b64):
    return base64.b64decode(b64)


failures = []


def check(cond, msg):
    print(("OK  " if cond else "BAD ") + msg)
    if not cond:
        failures.append(msg)


def et_ids(et):
    """ASP ids of an asp_evt chain, outermost first; stops at mt_evt/split."""
    ids = []
    while et.get("EvidenceT_CONSTRUCTOR") == "asp_evt":
        _, params, et = et["EvidenceT_BODY"]
        ids.append(params["ASP_ID"])
    return ids, et


# --- 1: catalog ---------------------------------------------------------------
cat, err = cvm(["--sidecar_catalog"])
check(cat is not None and cat.get("CVM_VERSION") == "0.6.0", f"catalog prints with CVM_VERSION ({err[:100] if cat is None else ''})")
if cat:
    ids = sorted(cat["SIDECAR_ASPS"]["ASP_Types"])
    check(ids == ["cvm:hashbytes", "cvm:hashfile", "cvm:input", "cvm:self", "cvm:stack", "cvm:version"], f"catalog lists six side-car ASPs ({ids})")
    check(set(cat["SIDECAR_ASPS"]["ASP_Comps"].values()) == {"goldenbytes_appr"}, "catalog duals are goldenbytes_appr")
    check(cat["ACTIONS"] == ["SELFCERT", "RUN_CERTIFIED"], "catalog lists both actions")

# --- 2: SELFCERT ----------------------------------------------------------------
sc, err = cvm([], action="SELFCERT")
check(sc is not None, f"SELFCERT succeeds ({err[:200] if sc is None else ''})")
if sc:
    check(sc["ACTION"] == "SELFCERT" and sc["SUCCESS"] is True, "SELFCERT response action and success")
    check(set(sc) >= {"PAYLOAD", "CERT", "PROTOCOL"}, "response has PAYLOAD, CERT, PROTOCOL")
    cert_raw, cert_et = sc["CERT"][0]["RawEv"], sc["CERT"][1]
    pay_raw, pay_et = sc["PAYLOAD"][0]["RawEv"], sc["PAYLOAD"][1]
    check(sc["PROTOCOL"] == E0, "SELFCERT PROTOCOL is empty evidence")
    check(pay_raw[1:] == cert_raw and len(pay_raw[0]) > 100, "PAYLOAD RawEv is [sig] ++ CERT RawEv")
    check(pay_et["EvidenceT_CONSTRUCTOR"] == "asp_evt" and pay_et["EvidenceT_BODY"][1]["ASP_ID"] == "sig"
          and pay_et["EvidenceT_BODY"][2] == cert_et, "PAYLOAD type is asp_evt sig CERT_type")
    ids, tail = et_ids(cert_et)
    # execution order reversed: branch (6) then detail: hashfile(hashfile), hashfile(sig), hashfile(cvm)
    check(ids[:6] == ["cvm:stack", "cvm:input", "cvm:input", "cvm:input", "cvm:self", "cvm:version"], f"CERT starts with the six-slot branch ({ids[:6]})")
    check(ids[6:] == ["cvm:hashfile"] * 3 and tail == {"EvidenceT_CONSTRUCTOR": "mt_evt"}, f"then three cvm:hashfile events ({ids[6:]})")
    check(len(cert_raw) == 9, f"CERT has 9 slots ({len(cert_raw)})")
    # which file each hashfile measured, from the type
    paths = []
    et = cert_et
    while et.get("EvidenceT_CONSTRUCTOR") == "asp_evt":
        _, params, et = et["EvidenceT_BODY"]
        if params["ASP_ID"] == "cvm:hashfile":
            paths.append(params["ASP_ARGS"]["filepath"])
    check(paths == [f"{ASP_BIN}/hashfile", f"{ASP_BIN}/sig", CVM], f"detail paths are manifest ASPs ascending then --cvm_binary ({[os.path.basename(p) for p in paths]})")
    stack, in_term, in_sess, in_man, self_, ver, h_hf, h_sig, h_cvm = cert_raw
    check(h_hf == sha_b64(open(f"{ASP_BIN}/hashfile", "rb").read()) and h_sig == sha_b64(open(f"{ASP_BIN}/sig", "rb").read()), "per-ASP digests match sha256 of the binaries")
    check(h_cvm == self_ == sha_b64(open(CVM, "rb").read()), "--cvm_binary digest equals cvm:self equals sha256(cvm)")
    check(stack == sha_b64(d(h_hf) + d(h_sig)), "cvm:stack == sha256(h_hashfile || h_sig) in ascending id order")
    check(d(ver) == b"0.6.0", "cvm:version is the release")
    sc2, _ = cvm([], action="SELFCERT")
    check(sc2 is not None and sc2["CERT"][0]["RawEv"][:6] == cert_raw[:6], "SELFCERT branch slots deterministic")

# --- 3: RUN_CERTIFIED ----------------------------------------------------------
plain, err_p = cvm([], action="RUN")
rc, err = cvm([], action="RUN_CERTIFIED")
check(plain is not None and rc is not None, f"plain RUN and RUN_CERTIFIED both succeed ({(err_p or err)[:200] if plain is None or rc is None else ''})")
if plain and rc and sc:
    check("CERT" not in plain and "PROTOCOL" not in plain and plain["ACTION"] == "RUN", "plain RUN response is unchanged (no CERT/PROTOCOL)")
    check(rc["ACTION"] == "RUN_CERTIFIED", "RUN_CERTIFIED response action")
    check(rc["PROTOCOL"] == plain["PAYLOAD"], "PROTOCOL equals plain RUN PAYLOAD byte for byte")
    c_raw, c_et = rc["CERT"][0]["RawEv"], rc["CERT"][1]
    p_raw = rc["PROTOCOL"][0]["RawEv"]
    pay_raw, pay_et = rc["PAYLOAD"][0]["RawEv"], rc["PAYLOAD"][1]
    check(len(c_raw) == 6 and et_ids(c_et)[0] == ["cvm:stack", "cvm:input", "cvm:input", "cvm:input", "cvm:self", "cvm:version"], "CERT is the six-slot branch")
    check(c_raw == sc["CERT"][0]["RawEv"][:6], "certified run's six slots equal SELFCERT's prefix (stack, inputs, self, version)")
    check(pay_raw == [pay_raw[0]] + c_raw + p_raw, "PAYLOAD RawEv is [sig] ++ CERT ++ PROTOCOL")
    body = pay_et["EvidenceT_BODY"]
    check(pay_et["EvidenceT_CONSTRUCTOR"] == "asp_evt" and body[1]["ASP_ID"] == "sig"
          and body[2]["EvidenceT_CONSTRUCTOR"] == "split_evt"
          and body[2]["EvidenceT_BODY"] == [c_et, rc["PROTOCOL"][1]], "PAYLOAD type is asp_evt sig (split_evt CERT_type PROTOCOL_type)")
    # signature over the decoded slots it covers
    if os.path.exists(PUBKEY) and shutil.which("openssl"):
        msg = b"".join(d(x) for x in c_raw + p_raw)
        open(f"{TMP}/msg", "wb").write(msg); open(f"{TMP}/sig.bin", "wb").write(d(pay_raw[0]))
        v = subprocess.run(["openssl", "dgst", "-sha256", "-verify", PUBKEY, "-signature", f"{TMP}/sig.bin", f"{TMP}/msg"],
                           capture_output=True, text=True)
        check(v.returncode == 0 and "OK" in v.stdout, f"outer signature verifies over CERT ++ PROTOCOL ({v.stdout.strip()} {v.stderr.strip()[:80]})")
    else:
        print("SKIP signature verification (no public key or openssl)")
    # certification used a session that typed only hashfile and sig
    check("cvm:" not in json.dumps(SESSION), "caller session typed no cvm: ids")

# --- 5: fail closed ------------------------------------------------------------
bad, err = cvm([], action="SELFCERT", manifest={"ASPS": ["sig", "hashfile", "no_such_asp"], "ASP_FS_MAP": {}, "POLICY": []})
check(bad is None and "no_such_asp" in err, f"manifest ASP without a binary fails SELFCERT closed ({err[:120]})")
bad, err = cvm([], action="SELFCERT", manifest={"ASPS": ["hashfile"], "ASP_FS_MAP": {}, "POLICY": []})
check(bad is None, f"manifest without sig fails closed ({err[:120]})")

print("\nPASS" if not failures else f"\nFAIL ({len(failures)}): " + "; ".join(failures))
sys.exit(0 if not failures else 1)
