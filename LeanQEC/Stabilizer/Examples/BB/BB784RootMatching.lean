import LeanQEC.Stabilizer.Examples.BB.BB784NormalizedCycles
import LeanQEC.Stabilizer.Examples.BB.BB784ComposedCertificate

/-! Isolate the remaining finite root-matching obligation. This file does not
assert that matching succeeds or that the search roots are accepted. -/
namespace BB784RootMatching
open GrowthSearchBounds GrowthSearchChecker GrowthSearchSparse

/-- The root may be a subset of the enumerated cycle. Coordinate is the existing
pullback map, so the direction is fixed by mem_support_move. -/
def BaseMatches : Prop :=
  ∀ q : Fin 784, q = 0 ∨ q = 392 → ∀ s ∈ BB784CycleEnumeration.cyclesAt q,
    ∃ g a, a ∈ BB784CycleRoots.raw ∧ a.toNode.forbidden = ∅ ∧
      ∀ b ∈ a.toNode.chosen, BB784RootSymmetry.coordinate g b ∈ s.bits

/-- All structural coverage work reduces to BaseMatches; full root acceptance
remains a separate obligation in the final distance theorem. -/
theorem rawCovers23 (matching : BaseMatches) : BB784ComposedCertificate.RawCovers 23 := by
  intro x hx hw
  have hn : x ≠ 0 := by intro he; exact hx.2.1 (he ▸ BB784_X.rowSpace.zero_mem)
  have hs : (support x).card < 30 := by
    change hammingNorm x < 30
    omega
  obtain ⟨g₁, q, s, hq, hm, hsupport⟩ := BB784NormalizedCycles.covers_two_basepoints x hx.1 hn hs
  obtain ⟨g₂, a, ha, hf, hc⟩ := matching q hq s hm
  refine ⟨((g₁, false), g₂), a, ha, ?_, ?_⟩
  · intro b hb
    change b ∈ support (BB784RootSymmetry.move g₂ (BB784RootSymmetry.move (g₁, false) x))
    rw [BB784RootSymmetry.mem_support_move]
    exact hsupport _ (hc b hb)
  · rw [hf]
    exact Finset.disjoint_empty_left _

theorem distance_eq_24 (matching : BaseMatches) (fuel : Nat)
    (accepted : sharedRoots BB784SparseInput.tables BB784SparseBasis.basis
      23 fuel BB784CycleRoots.roots = true) :
    BB784_css.toBSM.distance (by norm_num) = 24 :=
  BB784ComposedCertificate.distance_eq_24 fuel (rawCovers23 matching) accepted

end BB784RootMatching
#print axioms BB784RootMatching.rawCovers23
#print axioms BB784RootMatching.distance_eq_24
