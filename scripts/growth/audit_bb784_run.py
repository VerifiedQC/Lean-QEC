"""Check each cache receipt against its Lean source, .olean and log."""
from pathlib import Path
import argparse
import hashlib
import json
import re

root = Path(__file__).resolve().parents[2]
bb = Path("LeanQEC/Stabilizer/Examples/BB")


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def audit(lib, receipts, dynlib):
    library = sha(dynlib)
    leaf = sha(lib/bb/"BB784Leaf.olean")
    missing = []
    results = []
    toolchains = set()
    for i in range(285):
        key = f"Part{i:03}"
        path = receipts/(key+".json")
        if not path.exists():
            missing.append(i)
            continue
        record = json.loads(path.read_text())
        inputs = record["inputs"]
        rel = bb/"BB784Pieces"/key
        log = path.with_suffix(".log")
        text = log.read_text()
        toolchains.add(inputs["toolchain"])
        expected = f"BB784Proof.part{i:03}"
        if not (record["passed"] and record["exit"] == 0
                and inputs["dynlib"] == library and inputs["plan"] == leaf
                and inputs["source"] == sha((root/rel).with_suffix(".lean"))
                and record["olean"] == sha((lib/rel).with_suffix(".olean"))
                and record["log"] == sha(log)
                and f"'{expected}' depends on axioms:" in text
                and expected+"._native.native_decide.ax_" in text
                and "sorry" not in text):
            raise ValueError(f"unverified leaf {i}")
        peak = re.search(r"(\d+) +maximum resident set size", text)
        results.append(dict(index=i, seconds=record["seconds"], rss=int(peak[1]) if peak else None,
                            source=inputs["source"], olean=record["olean"], log=record["log"]))
    if len(toolchains) > 1:
        raise ValueError("mixed Lean versions")
    return dict(verified=len(results), missing=missing, toolchains=sorted(toolchains),
                library=library, leaf=leaf, results=results)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ["lib", "receipts", "dynlib"]:
        parser.add_argument("--"+arg, type=Path, required=True)
    result = audit(**vars(parser.parse_args()))
    print(json.dumps(result, indent=2))
    if result["missing"]:
        raise SystemExit("Missing leaves. No complete distance result.")
