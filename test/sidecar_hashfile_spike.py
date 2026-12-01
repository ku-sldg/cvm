"""Spike test for the cvm:hashfile side-car ASP (docs/self_certification_plan.md, phase 1).

Runs one lseq term that measures the CVM binary, hashfile and sig with both
cvm:hashfile (served inline by the CVM) and asp-libs hashfile, and checks all
slots agree with an independent sha256.  Needs a built CVM and asp-libs.

    python3 -I test/sidecar_hashfile_spike.py
"""
import json, subprocess, sys, os, base64, hashlib
SP = os.environ.get("TMPDIR", "/tmp").rstrip("/")
WS = os.path.expanduser("~/Claude_workspace")
CVM = f"{WS}/cvm/_build/default/theories/cvm"
ASP_BIN = f"{WS}/asp-libs/target/release"
targets = [CVM, f"{ASP_BIN}/hashfile", f"{ASP_BIN}/sig"]

ext = {"FWD": {"FWD": "EXTEND", "_BODY": 1, "EvInSig": "NONE"}, "ATTRS": []}
session = {"Session_Plc": "P0", "Plc_Mapping": {}, "PubKey_Mapping": {},
           "Session_Context": {"ASP_Types": {"cvm:hashfile": ext, "hashfile": ext}, "ASP_Comps": {}}}
manifest = {"ASPS": ["hashfile"], "ASP_FS_MAP": {}, "POLICY": []}

def aspc(aid, args):
    return {"TERM_CONSTRUCTOR": "asp", "TERM_BODY": {"ASP_CONSTRUCTOR": "ASPC",
            "ASP_BODY": {"ASP_ID": aid, "ASP_ARGS": args}}}
def lseq(a, b):
    return {"TERM_CONSTRUCTOR": "lseq", "TERM_BODY": [a, b]}
steps = []
for t in targets:
    steps.append(aspc("cvm:hashfile", {"filepath": t}))
    steps.append(aspc("hashfile", {"filepath": t, "env_var": ""}))
term = steps[-1]
for s in reversed(steps[:-1]):
    term = lseq(s, term)
req = {"TYPE": "REQUEST", "ACTION": "RUN", "ATTESTATION_SESSION": session, "REQ_PLC": "P0",
       "EVIDENCE": [{"RawEv": []}, {"EvidenceT_CONSTRUCTOR": "mt_evt"}], "TERM": term}
mp, rp = f"{SP}/manifest.json", f"{SP}/request.json"
json.dump(manifest, open(mp, "w")); json.dump(req, open(rp, "w"))
cmd = [CVM, "--manifest_file", mp, "--req_file", rp, "--asp_bin", ASP_BIN, "--log_level", "Info"]
r = subprocess.run(cmd, capture_output=True, text=True, stdin=subprocess.DEVNULL, timeout=120)
print("exit", r.returncode); print("stderr:", r.stderr[-2000:])
out = r.stdout.strip().splitlines()[-1] if r.stdout.strip() else ""
print("stdout tail:", out[:400])
resp = json.loads(out)
rawev = resp["PAYLOAD"][0]["RawEv"]
print("RawEv slots:", len(rawev))
# EXTEND prepends: RawEv is in reverse execution order.
slots = list(reversed(rawev))
ok = True
for i, t in enumerate(targets):
    want = base64.b64encode(hashlib.sha256(open(t, "rb").read()).digest()).decode()
    side, ext_ = slots[2*i], slots[2*i+1]
    status = "OK " if side == ext_ == want else "BAD"
    ok &= side == ext_ == want
    print(f"{status} {os.path.basename(t)}: sidecar={side} hashfile={ext_} python={want}")
print("PASS" if ok else "FAIL")
sys.exit(0 if ok else 1)
