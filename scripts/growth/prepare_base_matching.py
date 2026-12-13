"""Materialize untrusted witnesses; BB784MatchedRoots checks them in Lean."""
import json
from pathlib import Path
import argparse
p=argparse.ArgumentParser();p.add_argument('witnesses',type=Path);args=p.parse_args()
r=Path(__file__).resolve().parents[2]
ws=json.loads(args.witnesses.read_text())
s="""import LeanQEC.Stabilizer.Examples.BB.BB784MatchingChecker
namespace BB784MatchedRoots
open BB784MatchingChecker
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def decode (n : Nat) : Witness :=
  (n % 736, ((⟨n / 736 % 28, Nat.mod_lt _ (by decide)⟩,
    ⟨n / 736 / 28 % 14, Nat.mod_lt _ (by decide)⟩), n / 736 / 28 / 14 != 0))
"""
for q in [0,392]:
 codes=[i+736*(x+28*(y+14*int(f))) for base,bits,(i,x,y,f) in ws if base==q]
 s+=f'private def witnesses{q} : List Witness :=\n  ['+','.join(map(str,codes))+'].map decode\n'
 s+=f'theorem checked{q} : check (BB784CycleEnumeration.cyclesAt {q}) witnesses{q} = true := by\n  native_decide\n'
s+="""theorem baseMatches : BB784RootMatching.BaseMatches :=
  BB784MatchingChecker.baseMatches _ _ checked0 checked392
end BB784MatchedRoots
#print axioms BB784MatchedRoots.baseMatches
"""
(r/'LeanQEC/Stabilizer/Examples/BB/BB784MatchedRoots.lean').write_text(s)
