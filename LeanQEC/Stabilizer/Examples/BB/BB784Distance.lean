import LeanQEC.Stabilizer.Examples.BB.BB784Dimension
import LeanQEC.Stabilizer.Examples.BB.BB784MatchedCertificate
import LeanQEC.Stabilizer.Examples.BB.BB784Acceptance

/-! The Bravyi et al. bivariate bicycle code with ℓ = 28, m = 14,
A = x²⁶ + y⁶ + y⁸ and B = y⁷ + x⁹ + x²⁰.
Concrete rank, witness and search checks use native_decide. The worker
replay trusts Lean, leanc -O3, the linker and the loaded shared library.
Lean's --load-dynlib does not verify that the library matches the oleans.
See evidence/growth-bb784/leaf-checks for the independent rebuild check. -/

theorem BB784_distance_exact : BB784_css.toBSM.distance (by norm_num) = 24 :=
  BB784MatchedCertificate.distance_eq_24 23 BB784Proof.accepted

theorem BB784_stabilizer_distance_exact : BB784_css.toStabCode.distance = 24 :=
  DistanceCertificate.css_stabilizer_exact BB784_css BB784_distance_exact

/-- 784 physical qubits, 24 logical qubits, distance 24. -/
theorem BB784_exact :
    let C : StabCode 784 := BB784_css.toStabCode
    C.logical_dim = 2 ^ 24 ∧ C.distance = 24 :=
  ⟨BB784Rank.dimension, BB784_stabilizer_distance_exact⟩

/-- The library's parameter interface records a lower bound on distance. -/
theorem BB784_parameters : param_triple BB784_css.toStabCode 24 24 :=
  BB784_css.param_triple_of 24 24 BB784Rank.logical_qubits BB784_distance_exact.ge

#print axioms BB784_exact
