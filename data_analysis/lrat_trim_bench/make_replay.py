"""Build a one-lemma Lean replay file for one distance query of one code, from its cnf_gen module.

Usage: python make_replay.py <CODE> <z|x> <solver> <csv> <trimProofs:true|false> > out.lean
`simp` and the rest of the goal preparation are left exactly as in the cnf_gen module; the profiler is
on so their cost can be read from Lean's output, and `bv_decidet` records the stage times in <csv>.
"""
import re, sys
code, q, solver, csv, trim = sys.argv[1:6]
src = open(f"../../LeanQEC/Stabilizer/Examples/Benchmarks/cnf_gen/{code}_cnf.lean").read()
head = src[:src.index("set_option sat.solver")]
head = re.sub(r"set_option profiler.threshold \d+", "set_option profiler.threshold 200", head)
m = re.search(rf"set_option sat.solver \"[^\"]*{code}_{q}\.bat\" in\n(lemma .*?)\n  bv_decidet [^\n]*\n", src, re.S)
lemma = m.group(1).replace(f"{code}_dist_{q}_cnf", f"{code}_dist_{q}_replay")
print(head + f'set_option sat.solver "{solver}" in\n' + lemma +
      f'\n  bv_decidet "{csv}" (timeout := 99999) (maxSteps := 99999999) (trimProofs := {trim})\n')
