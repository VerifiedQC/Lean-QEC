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


modules = [Path("LeanQEC/Stabilizer/GrowthSearchKernel"), bb/"BB784Data", bb/"BB784Leaf"]


def manifest(lib, dynlib):
    """Bind actual input bytes. Both builds use the same checked-out Lean sources."""
    hashes = {}
    for mod in modules:
        hashes[str(mod)] = dict(source=sha((root/mod).with_suffix(".lean")),
                                olean=sha((lib/mod).with_suffix(".olean")),
                                c=sha(dynlib.parent/(mod.name+".c")),
                                object=sha(dynlib.parent/(mod.name+".o")))
    return dict(modules=hashes, dynlib=sha(dynlib))


def audit(lib, receipts, dynlib, independent):
    if independent.resolve() == dynlib.parent.resolve():
        raise ValueError("second build must have its own directory")
    inputs_now = manifest(lib, dynlib)
    rebuilt = manifest(independent/"lib", independent/dynlib.name)
    if inputs_now != rebuilt:
        raise ValueError("assembly inputs differ from independent Lean/C rebuild")
    snapshot = receipts/"inputs.json"
    if json.loads(snapshot.read_text()) != inputs_now:
        raise ValueError("assembly inputs differ from search inputs")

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
                library=library, leaf=leaf, modules=inputs_now["modules"], results=results)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ["lib", "receipts", "dynlib", "independent"]:
        parser.add_argument("--"+arg, type=Path, required=True)
    result = audit(**vars(parser.parse_args()))
    print(json.dumps(result, indent=2))
    if result["missing"]:
        raise SystemExit("Missing leaves. No complete distance result.")
