"""Solve one CNF under many CaDiCaL configurations and trim each proof with lrat-trim.

Usage: python sweep.py <cnf> <outdir> <cadical> <lrat-trim>
Writes <outdir>/<name>.lrat (raw), <outdir>/<name>.trim.lrat (lrat-trim), and sweep.csv.
Each configuration changes ONE option from the flags Lean's bv_decide passes by default.
"""
import csv, os, subprocess, sys, time

cnf, out, cadical, trim = sys.argv[1:5]
os.makedirs(out, exist_ok=True)
BASE = ["--lrat", "--binary=true", "--quiet", "--shrink=0", "--unsat"]  # what Lean's satQuery passes
CONFIGS = {
    "default": [],
    "bump0": ["--bump=false"],
    "reduceint100": ["--reduceint=100"],
    "reduceint1000": ["--reduceint=1000"],
    "restartint1": ["--restartint=1"],
    "restartint10": ["--restartint=10"],
    "phase0": ["--phase=false"],
    "lucky0": ["--lucky=false"],
    "elim0": ["--elim=false"],
    "chrono0": ["--chrono=0"],
    "chrono2": ["--chrono=2"],
    "shrink3": ["--shrink=3"],
    "probe0": ["--probe=false"],
    "vivify0": ["--vivify=false"],
    "subsume0": ["--subsume=false"],
    "inprocessing0": ["--inprocessing=false"],
    "sat_preset": ["PRESET", "--sat"],
    "default_preset": ["PRESET", "--default"],
    "stabilize0": ["--stabilize=false"],
    "minimize0": ["--minimize=false"],
}
rows = []
for name, opts in CONFIGS.items():
    raw = f"{out}/{name}.lrat"
    t0 = time.perf_counter()
    if opts[:1] == ["PRESET"]:  # presets reset earlier options, so they must come first
        flags = [opts[1]] + [b for b in BASE if b != "--unsat"]
    else:
        flags = BASE + opts
    r = subprocess.run([cadical, cnf, raw] + flags, capture_output=True, text=True)
    solve = time.perf_counter() - t0
    status = r.stdout.split("\n")[0]
    row = dict(config=name, flags=" ".join(flags), status=status, solve_s=round(solve, 3))
    if status.startswith("s UNSAT") and os.path.getsize(raw) > 0:
        trimmed = f"{out}/{name}.trim.lrat"
        t0 = time.perf_counter()
        subprocess.run([trim, "-q", "-f", raw, trimmed], check=True)
        row["trim_s"] = round(time.perf_counter() - t0, 3)
        row["raw_bytes"] = os.path.getsize(raw)
        row["trim_bytes"] = os.path.getsize(trimmed)
    print(row, flush=True)
    rows.append(row)
with open(f"{out}/sweep.csv", "w", newline="") as f:
    w = csv.DictWriter(f, fieldnames=["config", "flags", "status", "solve_s", "trim_s", "raw_bytes", "trim_bytes"])
    w.writeheader(); w.writerows(rows)
