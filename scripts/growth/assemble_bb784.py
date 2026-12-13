"""Elaborate the proof using the exact same lib directory as the search."""
import argparse
import os
from pathlib import Path
import re
import subprocess

from audit_bb784_run import audit, bb, modules, root

parser = argparse.ArgumentParser(description=__doc__)
for arg in ["lib", "receipts", "dynlib", "independent"]:
    parser.add_argument("--"+arg, type=Path, required=True)
args = parser.parse_args()
lib = args.lib.resolve()
os.environ["LEAN_PATH"] = str(lib) + os.pathsep + os.environ["LEAN_PATH"]
os.environ["LEAN_NUM_THREADS"] = "1"


def validate():
    result = audit(**vars(args))
    if result["missing"]:
        raise SystemExit("Incomplete leaf set")


def run(src, *options):
    subprocess.run(["lean", "-j1", "--root="+str(root), *options, src], check=True)


done = set(modules) | {bb/"BB784Pieces"/f"Part{i:03}" for i in range(285)}


def build(mod):
    if mod in done:
        return
    src = (root/mod).with_suffix(".lean")
    for name in re.findall(r"^import (LeanQEC\.[\w.]+)", src.read_text(), re.M):
        build(Path(*name.split(".")))
    if mod == bb/"BB784Acceptance":
        validate()
    target = (lib/mod).with_suffix(".olean")
    target.parent.mkdir(parents=True, exist_ok=True)
    print("Building", mod, flush=True)
    run(src, "-o", target)
    done.add(mod)


validate()
build(bb/"BB784Distance")
run(root/"scripts/CheckBB784Axioms.lean")
validate()
