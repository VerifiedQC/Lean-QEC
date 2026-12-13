import LeanQEC.Stabilizer.GrowthSearchReducerCertificate
open GrowthSearchReducerCertificate
namespace ReducerCertificateTests
private def rows : Fin 2 → BitVec 3 := ![3, 6]
private def good : List (Entry 3 2) := [⟨2,5,[0,1]⟩]
private def bad : List (Entry 3 2) := [⟨2,4,[0,1]⟩]
example : check rows good = true := by decide
example : check rows bad = false := by decide
-- Repetition, zero rows and unhelpful pivots do not invalidate membership.
example : check rows [⟨0,0,[0,0]⟩,⟨0,5,[0,1]⟩] = true := by decide
example : ∀ b ∈ GrowthSearchPacked.reducerVectors (basis good),
    b.2 ∈ Matrix.rowSpace (fun i => GrowthSearchMask.vector (rows i)) :=
  basis_mem rows good (by decide)
end ReducerCertificateTests
