-- Load the larger BB144 artifact first (Lean 4.30 macOS import-order constraint).
import LeanQEC.Stabilizer.Examples.BB.BB144Distance
import LeanQEC.Stabilizer.Examples.BB.BB72Distance
import Lean.Util.CollectAxioms

/- Fail CI if either exported exact-distance theorem uses an admitted proof. -/
open Lean Elab Command in
run_cmd do
  for decl in [``BB72_distance_exact, ``BB144_distance_exact,
      ``BB72_stabilizer_distance_exact, ``BB144_stabilizer_distance_exact] do
    let axioms ← collectAxioms decl
    if axioms.contains ``sorryAx then
      throwError "{decl} depends on sorryAx"
    logInfo m!"{decl}: {axioms}"
