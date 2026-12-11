"""Join sweep.csv with the replay rows and print/write one table per config.

Usage: python summarize.py <dir>
check_ms = lrat_read + expr_def + cert_def + verify (everything Lean does after the solver returns).
Columns: r = raw cadical proof, t = lrat-trim'd proof; +L = Lean's trimmer on, -L = off.
"""
import csv, sys
d = sys.argv[1]
sweep = {r["config"]: r for r in csv.DictReader(open(f"{d}/sweep.csv")) if r.get("trim_bytes")}
def rows(cfg, kind):
    try:
        return {r["label"]: r for r in csv.DictReader(open(f"{d}/replay/{cfg}.{kind}.csv"))}
    except FileNotFoundError:
        return {}
def chk(r):
    return sum(float(r[k]) for k in ("lrat_read", "expr_def", "cert_def", "verify"))
out = []
for cfg, s in sweep.items():
    o = dict(config=cfg, solve_s=s["solve_s"], raw_MB=round(int(s["raw_bytes"]) / 2**20, 2),
             lrattrim_MB=round(int(s["trim_bytes"]) / 2**20, 2), trim_s=s["trim_s"])
    for kind, k in (("raw", "r"), ("trim", "t")):
        rs = rows(cfg, kind)
        for lab, sfx in (("replay_trim", "+L"), ("replay_notrim", "-L")):
            if lab in rs:
                o[f"check_ms_{k}{sfx}"] = round(chk(rs[lab]), 1)
                o[f"verify_ms_{k}{sfx}"] = float(rs[lab]["verify"])
                if k == "r" and sfx == "+L":
                    o["steps"] = rs[lab]["lrat_steps"]; o["cert_MB"] = round(int(rs[lab]["cert_bytes"]) / 2**20, 2)
                if k == "r" and sfx == "-L":
                    o["cert_MB_noL"] = round(int(rs[lab]["cert_bytes"]) / 2**20, 2)
    out.append(o)
cols = list(dict.fromkeys(k for o in out for k in o))
w = csv.DictWriter(open(f"{d}/summary.csv", "w", newline=""), fieldnames=cols); w.writeheader(); w.writerows(out)
print("\t".join(cols))
for o in out: print("\t".join(str(o.get(c, "")) for c in cols))
