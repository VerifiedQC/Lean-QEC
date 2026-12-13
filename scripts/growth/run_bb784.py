"""Compile BB784 proof modules independently; no receipt supplies a Lean proof."""
import argparse
from audit_bb784_run import manifest
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import time

root = Path(__file__).resolve().parents[2]
bb = Path("LeanQEC/Stabilizer/Examples/BB")
def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--lib", type=Path, required=True, help="Lean output directory on LEAN_PATH")
    ap.add_argument("--lean", default="lean")
    ap.add_argument("--dynlib", type=Path, help="optional precompiled Lean dependencies")
    ap.add_argument("--receipts", type=Path, required=True)
    ap.add_argument("-j", type=int, choices=range(1,5), default=1)
    ap.add_argument("--leaves-only", action="store_true")
    ap.add_argument("--only", type=int, nargs="+", choices=range(285))
    args = ap.parse_args()
    args.receipts.mkdir(exist_ok=True, parents=True)
    os.environ["LEAN_NUM_THREADS"] = "1"
    if args.dynlib:
        inputs = manifest(args.lib, args.dynlib)
        snapshot = args.receipts/"inputs.json"
        if snapshot.exists() and json.loads(snapshot.read_text()) != inputs:
            raise SystemExit("Search inputs changed. Use a fresh results directory.")
        snapshot.write_text(json.dumps(inputs, indent=2)+"\n")
    common = dict(toolchain=subprocess.check_output([args.lean,"--version"], text=True).strip(),
                  dynlib=sha(args.dynlib) if args.dynlib else None,
                  plan=sha(args.lib/bb/"BB784Leaf.olean"))
    def check(name):
        path = root/bb/(name+".lean")
        out = args.lib/bb/(name+".olean")
        out.parent.mkdir(parents=True, exist_ok=True)
        key = path.stem
        receipt = args.receipts/(key+".json")
        log = receipt.with_suffix(".log")
        inputs = dict(**common, source=sha(path))
        if name.startswith("BB784Pieces/") and receipt.exists() and out.exists() and log.exists():
            old = json.loads(receipt.read_text())
            if old.get("passed") and old["inputs"] == inputs and old["olean"] == sha(out) and old["log"] == sha(log):
                return True
        cmd = [args.lean, "--root="+str(root), "-j1", "-o", str(out)]
        if args.dynlib and name.startswith("BB784Pieces/"):
            cmd.append("--load-dynlib="+str(args.dynlib.resolve()))
        cmd.append(str(path))
        if sys.platform == "darwin":
            cmd = ["/usr/bin/time", "-l"] + cmd
        print("start", key, time.ctime(), flush=True)
        start = time.monotonic()
        with log.open("w") as f:
            rc = subprocess.run(cmd, stdout=f, stderr=subprocess.STDOUT).returncode
        text = log.read_text()
        passed = rc == 0 and out.exists() and "sorry" not in text and "error:" not in text
        if name.startswith("BB784Pieces/"):
            passed = passed and f"'BB784Proof.part{key[-3:]}' depends on axioms" in text
        record = dict(inputs=inputs, exit=rc, passed=passed, seconds=time.monotonic()-start,
                      log=sha(log), olean=sha(out) if passed else None)
        receipt.write_text(json.dumps(record, indent=2)+"\n")
        print("PASS" if passed else "FAIL", key, record["seconds"], flush=True)
        return passed
    indices = args.only or list(range(285))
    with ThreadPoolExecutor(args.j) as pool:
        results = list(pool.map(check, [f"BB784Pieces/Part{i:03}" for i in indices]))
    if not all(results):
        raise SystemExit("Incomplete proof. Inspect failed logs.")
    if not args.only and not args.leaves_only:
        for name in ["BB784Assembly","BB784Acceptance","BB784Distance"]:
            if not check(name):
                raise SystemExit(name+" failed")
if __name__ == "__main__":
    main()
