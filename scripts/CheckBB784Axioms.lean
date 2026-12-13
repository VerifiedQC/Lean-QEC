import Lean.Elab.Command
import LeanQEC.Stabilizer.Examples.BB.BB784Distance
import Lean.Util.CollectAxioms

/- The concrete certificates use native_decide. Refuse any other extension
of the three standard axioms and require every scheduled native leaf. -/
open Lean Elab Command in
run_cmd do
  for decl in [``BB784_distance_exact, ``BB784_stabilizer_distance_exact, ``BB784_parameters, ``BB784_exact] do
    let axioms ← collectAxioms decl
    for a in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains a ||
          a.toString.contains "._native.native_decide.ax_" do
        throwError "{decl} depends on an unexpected axiom {a}"
    for i in [:285] do
      let tag := String.ofList (List.replicate (3 - (toString i).length) '0') ++ toString i
      let leafName := "BB784Proof.part" ++ tag ++ "._native.native_decide.ax_"
      unless axioms.any (fun a => a.toString.startsWith leafName) do
        throwError "{decl} lacks the native result from piece {i}"
    logInfo m!"{decl}: {axioms}"
