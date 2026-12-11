import LeanQEC.Stabilizer.Examples.BB.BB784MatchingChecker
open BB784MatchingChecker
example : check [] [] = true := by decide
example : check [] [(0,((0,0),false))] = false := by decide
example : check [BB784CycleEnumeration.initial 0] [] = false := by decide
example : matchWitness (BB784CycleEnumeration.initial 0) (736,((0,0),false)) = false := by
  native_decide
example : matchWitness (BB784CycleEnumeration.initial 0) (0,((0,0),false)) = false := by
  native_decide
