#!/bin/bash
# run_replay144.sh <dir> <q> : replay q's proofs through Lean. A = raw proof + Lean trimmer, B = lrat-trim'd proof, Lean trimmer off.
d=$1; q=$2; CODE=${CODE:-BB144}; VARIANTS=${VARIANTS:-"A B"}; H=$(cd "$(dirname "$0")" && pwd); R=$(cd "$H/../.." && pwd)
export PATH=$HOME/.elan/bin:$PATH
for v in $VARIANTS; do
  if [ $v = A ]; then lrat=$d/$q.lrat; trim=true; else lrat=$d/$q.trim.lrat; trim=false; fi
  csv=$d/replay_$q.$v.csv; rm -f $csv
  (cd $H && python3 make_replay.py $CODE $q $H/replay_solver.sh $csv $trim) > $d/replay_$q.$v.lean
  ( cd $R && REPLAY_LRAT=$lrat REPLAY_CNF=$R/bv_decide_queries/${CODE}_${q}_dist.cnf /usr/bin/time -l lake env lean $d/replay_$q.$v.lean ) > $d/replay_$q.$v.out 2> $d/replay_$q.$v.err
  echo "$q $v done rc=$?"
done
