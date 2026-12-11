"""Replay each proof in <dir>/sweep.csv through Lean's bv_decidet and record per-stage timings.

Usage: python replay.py <dir> <cnf> <project-root> [jobs]
For every config and both proof files (raw cadical LRAT, lrat-trim'd LRAT) a Lean process elaborates
replay_template.lean; the fake solver installs that proof. Lean's own trimmer is on in the first
lemma (`replay_trim`) and off in the second (`replay_notrim`). Rows land in <dir>/replay/<config>.<kind>.csv.
"""
import csv, os, subprocess, sys, shutil
from concurrent.futures import ThreadPoolExecutor
d, cnf, root = [os.path.abspath(a) for a in sys.argv[1:4]]
jobs = int(sys.argv[4]) if len(sys.argv) > 4 else 1
here = os.path.dirname(os.path.abspath(__file__))
tmpl = open(f"{here}/replay_template.lean").read()
os.makedirs(f"{d}/replay", exist_ok=True)
configs = [r["config"] for r in csv.DictReader(open(f"{d}/sweep.csv")) if r.get("trim_bytes")]
env0 = dict(os.environ, PATH=os.path.expanduser("~/.elan/bin") + ":" + os.environ["PATH"])

def run(job):
    cfg, kind = job
    lrat = f"{d}/{cfg}.lrat" if kind == "raw" else f"{d}/{cfg}.trim.lrat"
    out = f"{d}/replay/{cfg}.{kind}.csv"
    if os.path.exists(out): os.remove(out)
    lean = f"{d}/replay/{cfg}.{kind}.lean"
    open(lean, "w").write(tmpl.replace("__SOLVER__", f"{here}/replay_solver.sh").replace("__CSV__", out))
    env = dict(env0, REPLAY_LRAT=lrat, REPLAY_CNF=cnf)
    r = subprocess.run(["lake", "env", "lean", lean], cwd=root, env=env, capture_output=True, text=True)
    print(cfg, kind, "rc", r.returncode, (r.stdout + r.stderr)[-300:].replace("\n", " "), flush=True)

with ThreadPoolExecutor(jobs) as ex:
    list(ex.map(run, [(c, k) for c in configs for k in ("raw", "trim")]))
