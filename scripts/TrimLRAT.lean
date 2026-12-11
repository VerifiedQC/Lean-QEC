import Lean.Elab.Tactic.BVDecide.Frontend.BVTrace
open Std.Tactic.BVDecide.LRAT
open Lean.Elab.Tactic.BVDecide.LRAT

def main (args : List String) : IO Unit := do
  match args with
  | [input, output] =>
    let proof ← loadLRATProof input
    let trimmed ← IO.ofExcept (trim proof)
    dumpLRATProof output trimmed true
    IO.println s!"Trimmed {proof.size} actions to {trimmed.size}"
  | _ => throw (IO.userError "usage: TrimLRAT input output")
