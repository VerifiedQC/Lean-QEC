"""Cube-and-conquer prototype: split a distance CNF on chosen input variables, solve every cube in parallel.

Usage: python cubes.py <cnf> <outdir> <cadical> <lrat-trim> <workers> <name> <var> [<var> ...]
A cube fixes the chosen variables to one of the 2^b assignments (as appended unit clauses), so the cubes
cover every case by construction, whichever variables are chosen; the choice only affects how balanced the
pieces are. Each cube is solved with the flags Lean's bv_decide passes to CaDiCaL, then trimmed.
Writes <outdir>/<name>/cubes.csv with per-cube solve time, trim time and proof sizes.
"""
import csv, itertools, os, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor
cnf, out, cadical, trim, workers, name = sys.argv[1:7]
vs = [int(v) for v in sys.argv[7:]]
workers = int(workers)
d = f"{out}/{name}"; os.makedirs(d, exist_ok=True)
lines = open(cnf).read().split("\n")
_, _, nv, nc = lines[0].split()
body = "\n".join(lines[1:]).rstrip("\n")
assert len(set(vs)) == len(vs)
cubes = list(itertools.product([False, True], repeat=len(vs)))
FLAGS = ["--lrat", "--binary=true", "--quiet", "--shrink=0", "--unsat"]

def run(i):
    bits = cubes[i]
    tag = "".join("1" if b else "0" for b in bits)
    f = f"{d}/c{tag}"
    with open(f + ".cnf", "w") as g:
        g.write(f"p cnf {nv} {int(nc) + len(vs)}\n{body}\n")
        for v, b in zip(vs, bits): g.write(f"{v if b else -v} 0\n")
    t0 = time.perf_counter()
    r = subprocess.run([cadical, f + ".cnf", f + ".lrat"] + FLAGS, capture_output=True, text=True)
    solve = time.perf_counter() - t0
    st = r.stdout.split("\n")[0]
    row = dict(cube=tag, status=st, solve_s=round(solve, 2))
    if st.startswith("s UNSAT"):
        t0 = time.perf_counter()
        subprocess.run([trim, "-q", "-f", f + ".lrat", f + ".trim.lrat"], check=True)
        row.update(trim_s=round(time.perf_counter() - t0, 2), raw_bytes=os.path.getsize(f + ".lrat"),
                   trim_bytes=os.path.getsize(f + ".trim.lrat"))
    os.remove(f + ".lrat")  # keep disk use bounded; the trimmed proof is what would be checked
    print(row, flush=True)
    return row

t0 = time.perf_counter()
with ThreadPoolExecutor(workers) as ex:
    rows = list(ex.map(run, range(len(cubes))))
wall = time.perf_counter() - t0
with open(f"{d}/cubes.csv", "w", newline="") as f:
    w = csv.DictWriter(f, fieldnames=["cube", "status", "solve_s", "trim_s", "raw_bytes", "trim_bytes"]); w.writeheader(); w.writerows(rows)
ok = [r for r in rows if r["status"].startswith("s UNSAT")]
print(f"SUMMARY {name}: cubes={len(rows)} unsat={len(ok)} wall={wall:.1f}s max_cube={max(r['solve_s'] for r in rows)}s "
      f"sum_solve={sum(r['solve_s'] for r in rows):.1f}s raw={sum(r.get('raw_bytes',0) for r in rows)/2**20:.0f}MB "
      f"trim={sum(r.get('trim_bytes',0) for r in rows)/2**20:.0f}MB")
