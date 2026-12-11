#!/bin/bash
# solve_trim.sh <cnf> <outprefix> : CaDiCaL with Lean's default bv_decide flags, then lrat-trim.
# Writes <outprefix>.lrat, <outprefix>.trim.lrat and <outprefix>.times (wall-clock seconds).
cnf=$1; p=$2
CAD=$(dirname $(elan which lean))/cadical
TRIM=${LRAT_TRIM:-lrat-trim}
t0=$(python3 -c 'import time;print(time.perf_counter())')
$CAD "$cnf" "$p.lrat" --lrat --binary=true --quiet --shrink=0 --unsat > "$p.status"
t1=$(python3 -c 'import time;print(time.perf_counter())')
$TRIM -q -f "$p.lrat" "$p.trim.lrat"
t2=$(python3 -c 'import time;print(time.perf_counter())')
python3 - "$p" "$t0" "$t1" "$t2" <<'PY'
import sys,os
p,t0,t1,t2=sys.argv[1],*map(float,sys.argv[2:])
print(f"status={open(p+'.status').readline().strip()} solve_s={t1-t0:.1f} trim_s={t2-t1:.1f} raw_bytes={os.path.getsize(p+'.lrat')} trim_bytes={os.path.getsize(p+'.trim.lrat')}", file=open(p+'.times','w'))
PY
cat "$p.times"
