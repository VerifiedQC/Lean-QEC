import LeanQEC.Stabilizer.GrowthSearchBounds
import LeanQEC.Stabilizer.GrowthSearchChecker

/-! Connecting the proved executable search to the sector-distance contract.
Singleton roots are complete but too expensive for the intended BB784 run;
short-cycle/symmetry coverage is a separate outstanding optimization proof.
-/
namespace GrowthSearchCertificate
open GrowthSearchBounds GrowthSearchChecker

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

end GrowthSearchCertificate
#print axioms GrowthSearchCertificate.singletonCertificate_sound
