import LeanQEC.Stabilizer.GrowthSearchBounds
import LeanQEC.Stabilizer.GrowthSearchChecker
import LeanQEC.Stabilizer.GrowthSearchTriviality

/-! Connecting the proved executable search to the sector-distance contract.
Singleton roots are complete but too expensive for the intended BB784 run;
short-cycle/symmetry coverage is a separate outstanding optimization proof.
-/
namespace GrowthSearchCertificate
open GrowthSearchBounds GrowthSearchChecker GrowthSearchTriviality

lemma dot_eq_sum_support {n : ℕ} (row x : Fin n → ZMod 2) :
    row ⬝ᵥ x = ∑ q ∈ support x, row q := by
  unfold dotProduct support
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro q _
  have hb : x q = 0 ∨ x q = 1 := by
    have bits : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by
      intro z
      fin_cases z
      · exact Or.inl rfl
      · exact Or.inr rfl
    exact bits (x q)
  rcases hb with h | h <;> simp [h]

/-- A fully specified reference certificate: exclude every nonempty minimum
logical support using all singleton roots and the generator overlap bounds. -/
def singletonCertificate {n r s : ℕ}
    (H : Matrix (Fin r) (Fin n) (ZMod 2))
    (S : Matrix (Fin s) (Fin n) (ZMod 2)) (d fuel : ℕ) : Bool :=
  (List.finRange n).all (fun q => prunedExcludes H
    ((List.finRange s).map (fun i => support (S i))) (d - 1) fuel ⟨{q}, ∅⟩)

/-- A true executable certificate yields the actual sector lower-bound contract,
not merely a claim about the search implementation. -/
theorem singletonCertificate_sound {n r s : ℕ}
    (H : Matrix (Fin r) (Fin n) (ZMod 2))
    (S : Matrix (Fin s) (Fin n) (ZMod 2)) (d fuel : ℕ)
    (hSK : S.rowSpace ≤ LinearMap.ker H.toLin')
    (hcert : singletonCertificate H S d fuel = true) :
    DistanceCertificate.SectorLowerBound H S d := by
  intro x hxK hxS
  by_contra hn
  have hxlt : hammingNorm x < d := Nat.lt_of_not_ge hn
  obtain ⟨y, hy, hyw⟩ := exists_minimal_logical (LinearMap.ker H.toLin')
    S.rowSpace x hxK hxS
  have hsize : (support y).card ≤ d - 1 := by
    change hammingNorm y ≤ d - 1
    omega
  have hnonempty : (support y).Nonempty := by
    by_contra h
    have he := Finset.not_nonempty_iff_eq_empty.mp h
    have hw : hammingNorm y = 0 := by
      change (support y).card = 0
      simp [he]
    have hy0 := hammingNorm_eq_zero.mp hw
    exact hy.2.1 (hy0 ▸ S.rowSpace.zero_mem)
  obtain ⟨q, hq⟩ := hnonempty
  have hex : prunedExcludes H ((List.finRange s).map (fun i => support (S i)))
      (d - 1) fuel ⟨{q}, ∅⟩ = true :=
    List.all_eq_true.mp hcert q (by simp)
  apply prunedExcludes_sound H ((List.finRange s).map (fun i => support (S i)))
    (d - 1) fuel ⟨{q}, ∅⟩ hex (support y) hsize ?_ ?_
    ⟨Finset.singleton_subset_iff.mpr hq, by simp⟩
  · intro i
    rw [← dot_eq_sum_support]
    exact (mem_ker_iff_dotProd_rows_eq_zero H y).mp hy.1 i
  · intro stab hstab
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hstab
    exact minimal_logical_overlap (LinearMap.ker H.toLin') S.rowSpace hSK y hy
      (S i) Matrix.row_mem_rowSpace

/-- Search with the additional certified stabilizer-membership pruning rule. -/
def minimalExcludes {n r s : ℕ}
    (H : Matrix (Fin r) (Fin n) (ZMod 2))
    (S : Matrix (Fin s) (Fin n) (ZMod 2)) (basis : List (ReducerRow n))
    (budget fuel : ℕ) (node : Node (Fin n)) : Bool :=
  let stabs := (List.finRange s).map (fun i => support (S i))
  growthExcludes ((List.finRange r).map H) (List.finRange n)
    (fun node => coverPrune H stabs budget node || trivialPrune basis node)
    (overlapEligible stabs) fuel node

theorem minimalExcludes_sound {n r s : ℕ}
    (H : Matrix (Fin r) (Fin n) (ZMod 2))
    (S : Matrix (Fin s) (Fin n) (ZMod 2)) (basis : List (ReducerRow n))
    (hSK : S.rowSpace ≤ LinearMap.ker H.toLin')
    (hb : ∀ b ∈ basis, b.2 ∈ S.rowSpace)
    (budget fuel : ℕ) (node : Node (Fin n))
    (h : minimalExcludes H S basis budget fuel node = true)
    (x : Fin n → ZMod 2) (hx : MinimalLogical (LinearMap.ker H.toLin') S.rowSpace x)
    (hsize : hammingNorm x ≤ budget) : ¬ Compatible node (support x) := by
  let stabs := (List.finRange s).map (fun i => support (S i))
  have zeros : ∀ y, MinimalLogical (LinearMap.ker H.toLin') S.rowSpace y →
      ∀ i, ∑ q ∈ support y, H i q = 0 := by
    intro y hy i
    rw [← dot_eq_sum_support]
    exact (mem_ker_iff_dotProd_rows_eq_zero H y).mp hy.1 i
  have overlaps : ∀ y, MinimalLogical (LinearMap.ker H.toLin') S.rowSpace y →
      ∀ stab ∈ stabs, 2 * (support y ∩ stab).card ≤ stab.card := by
    intro y hy stab hstab
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hstab
    exact minimal_logical_overlap (LinearMap.ker H.toLin') S.rowSpace hSK y hy
      (S i) Matrix.row_mem_rowSpace
  apply growthExcludes_sound ((List.finRange r).map H) (List.finRange n)
    (fun t => ∃ y, t = support y ∧
      MinimalLogical (LinearMap.ker H.toLin') S.rowSpace y ∧ hammingNorm y ≤ budget)
    (fun node => coverPrune H stabs budget node || trivialPrune basis node)
    (overlapEligible stabs) ?_ ?_ ?_ ?_ fuel node h (support x)
    ⟨x, rfl, hx, hsize⟩
  · rintro t ⟨y, rfl, hy, _⟩ row hrow
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hrow
    exact zeros y hy i
  · intros; simp
  · rintro node t ⟨y, rfl, hy, hw⟩ hs
    have hcover := coverPrune_sound H stabs budget node (support y) hs hw
      (zeros y hy) (overlaps y hy)
    have htrivial := trivialPrune_sound (LinearMap.ker H.toLin') S.rowSpace hSK
      basis hb y hy node hs
    simp [hcover, htrivial]
  · rintro node t ⟨y, rfl, hy, _⟩ hs q hq hn
    exact overlapEligible_preserves stabs node (support y) hs (overlaps y hy) q hq hn

/-- A general root-family interface. Its coverage premise is explicit; no
unchecked cycle-orbit list is implicitly treated as a complete family. -/
def rootsCertificate {n r s : ℕ}
    (H : Matrix (Fin r) (Fin n) (ZMod 2))
    (S : Matrix (Fin s) (Fin n) (ZMod 2)) (basis : List (ReducerRow n))
    (d fuel : ℕ) (roots : List (Node (Fin n))) : Bool :=
  roots.all (minimalExcludes H S basis (d - 1) fuel)

theorem rootsCertificate_sound {n r s : ℕ}
    (H : Matrix (Fin r) (Fin n) (ZMod 2))
    (S : Matrix (Fin s) (Fin n) (ZMod 2)) (basis : List (ReducerRow n))
    (hSK : S.rowSpace ≤ LinearMap.ker H.toLin')
    (hb : ∀ b ∈ basis, b.2 ∈ S.rowSpace)
    (d fuel : ℕ) (roots : List (Node (Fin n)))
    (coverage : ∀ x, MinimalLogical (LinearMap.ker H.toLin') S.rowSpace x →
      hammingNorm x < d → ∃ root ∈ roots, Compatible root (support x))
    (hcert : rootsCertificate H S basis d fuel roots = true) :
    DistanceCertificate.SectorLowerBound H S d := by
  intro x hxK hxS
  by_contra hn
  obtain ⟨y, hy, hw⟩ := exists_minimal_logical (LinearMap.ker H.toLin')
    S.rowSpace x hxK hxS
  have hylt : hammingNorm y < d := lt_of_le_of_lt hw (Nat.lt_of_not_ge hn)
  obtain ⟨root, hr, hcompat⟩ := coverage y hy hylt
  have hex := List.all_eq_true.mp hcert root hr
  exact minimalExcludes_sound H S basis hSK hb (d - 1) fuel root hex y hy
    (by omega) hcompat

end GrowthSearchCertificate
#print axioms GrowthSearchCertificate.singletonCertificate_sound

#print axioms GrowthSearchCertificate.minimalExcludes_sound
#print axioms GrowthSearchCertificate.rootsCertificate_sound
