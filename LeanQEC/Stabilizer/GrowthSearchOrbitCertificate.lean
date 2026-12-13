import LeanQEC.Stabilizer.GrowthSearchCertificate

/-! Root coverage after a weight-preserving logical transport. No concrete
symmetry, orbit enumeration, or short-cycle coverage is assumed implicitly. -/
namespace GrowthSearchCertificate
open GrowthSearchBounds GrowthSearchChecker

/-- A map preserving kernel membership, reflecting stabilizer membership, and
preserving weight sends minimum logical operators to minimum logical operators.
No involution assumption is needed, so cyclic translations are permitted. -/
theorem minimalLogical_transport {n : ℕ}
    (K S : Submodule (ZMod 2) (Fin n → ZMod 2))
    (f : (Fin n → ZMod 2) → (Fin n → ZMod 2))
    (hK : ∀ x, x ∈ K → f x ∈ K)
    (hS : ∀ x, f x ∈ S → x ∈ S)
    (hw : ∀ x, hammingNorm (f x) = hammingNorm x)
    (x : Fin n → ZMod 2) (hx : MinimalLogical K S x) :
    MinimalLogical K S (f x) := by
  refine ⟨hK x hx.1, fun hs => hx.2.1 (hS x hs), ?_⟩
  intro y hyK hyS
  rw [hw]
  exact hx.2.2 y hyK hyS

/-- Root representatives need only cover a transported minimum logical support.
Every allowed transport has explicit preservation premises. The root list is
exactly the list checked by the acceptance premise. -/
theorem rootsCertificate_sound_of_transported_coverage {n r s : ℕ} {ι : Type*}
    (H : Matrix (Fin r) (Fin n) (ZMod 2))
    (S : Matrix (Fin s) (Fin n) (ZMod 2))
    (basis : List (GrowthSearchTriviality.ReducerRow n))
    (hSK : S.rowSpace ≤ LinearMap.ker H.toLin')
    (hb : ∀ b ∈ basis, b.2 ∈ S.rowSpace)
    (move : ι → (Fin n → ZMod 2) → (Fin n → ZMod 2))
    (hK : ∀ g x, x ∈ LinearMap.ker H.toLin' → move g x ∈ LinearMap.ker H.toLin')
    (hS : ∀ g x, move g x ∈ S.rowSpace → x ∈ S.rowSpace)
    (hw : ∀ g x, hammingNorm (move g x) = hammingNorm x)
    (d fuel : ℕ) (roots : List (Node (Fin n)))
    (coverage : ∀ x, MinimalLogical (LinearMap.ker H.toLin') S.rowSpace x →
      hammingNorm x < d → ∃ g root, root ∈ roots ∧ Compatible root (support (move g x)))
    (accepted : rootsCertificate H S basis d fuel roots = true) :
    DistanceCertificate.SectorLowerBound H S d := by
  intro x hxK hxS
  by_contra hn
  obtain ⟨y, hy, hwy⟩ := exists_minimal_logical (LinearMap.ker H.toLin') S.rowSpace x hxK hxS
  have hylt : hammingNorm y < d := lt_of_le_of_lt hwy (Nat.lt_of_not_ge hn)
  obtain ⟨g, root, hr, hc⟩ := coverage y hy hylt
  have ht := minimalLogical_transport (LinearMap.ker H.toLin') S.rowSpace
    (move g) (hK g) (hS g) (hw g) y hy
  have he := List.all_eq_true.mp accepted root hr
  exact minimalExcludes_sound H S basis hSK hb (d - 1) fuel root he
    (move g y) ht (by rw [hw]; omega) hc

end GrowthSearchCertificate
#print axioms GrowthSearchCertificate.minimalLogical_transport
#print axioms GrowthSearchCertificate.rootsCertificate_sound_of_transported_coverage
