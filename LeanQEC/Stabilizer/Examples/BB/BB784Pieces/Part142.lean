import LeanQEC.Stabilizer.Examples.BB.BB784Leaf

namespace BB784Proof
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem part142 : fastCheckPiece 142 = true := by native_decide
end BB784Proof
#print axioms BB784Proof.part142
