import LeanQEC.Stabilizer.Examples.BB.BB784Basepoint
import LeanQEC.Stabilizer.Examples.BB.BB784ComposedCertificate

namespace BB784BasepointTests
set_option maxRecDepth 100000

example : BB784Basepoint.base 391 = 0 ∧ BB784Basepoint.base 392 = 392 ∧
    BB784Basepoint.base 783 = 392 := by decide

example : BB784Basepoint.columns (BB784Basepoint.shift 783) 392 = 783 := by decide

/-- Pullback direction: one positive y step takes basepoint zero to bit one. -/
example : BB784RootSymmetry.coordinate ((0,1),false) 0 = 1 ∧
    BB784RootSymmetry.coordinate ((0,1),false) 1 ≠ 0 := by decide

/-- Nested movement composes coordinate maps in reverse application order. -/
theorem composed_apply (g : BB784ComposedCertificate.Symmetry × BB784ComposedCertificate.Symmetry)
    (x : Fin 784 → ZMod 2) (q : Fin 784) :
    BB784ComposedCertificate.move g x q = x
      (BB784RootSymmetry.coordinate g.1 (BB784RootSymmetry.coordinate g.2 q)) := by
  simp [BB784ComposedCertificate.move, BB784RootSymmetry.move_apply]

end BB784BasepointTests
#print axioms BB784BasepointTests.composed_apply
