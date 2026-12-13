import LeanQEC.Stabilizer.GrowthSearchMask

namespace GrowthSearchMask.Tests

example : count (0 : BitVec 0) = 0 := by decide
example : count (BitVec.ofNat 64 (2 ^ 63 + 1)) = 2 := by decide
example : oddOverlap (0b1100 : BitVec 4) 0b1010 = true := by decide
example : oddOverlap (0b1100 : BitVec 4) 0b1111 = false := by decide

/-- Root, one child and its child each count once. -/
example : run (fun s : PackedNode 2 => decide (count s.chosen = 2))
    (fun _ => false)
    (fun s => if s.chosen.getLsbD 0 then [1] else [0]) 2 ⟨0, 0⟩ = (true, 3) := by decide

/-- A false first child prevents visiting the second child. -/
example : run (fun _ : PackedNode 2 => false) (fun _ => false)
    (fun _ => [0, 1]) 1 ⟨0, 0⟩ = (false, 2) := by decide

example : run (fun _ : PackedNode 2 => false) (fun _ => false)
    (fun _ => [0, 1]) 0 ⟨0, 0⟩ = (false, 1) := by decide

end GrowthSearchMask.Tests
