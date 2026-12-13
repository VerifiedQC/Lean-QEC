import LeanQEC.Stabilizer.Examples.BB.BB784Witness
import LeanQEC.Stabilizer.SectorPermutation
import LeanQEC.Stabilizer.GrowthSearchBounds

/-! Verified X/Z sector transport for BB784. This does not prove either sector's
lower bound. Concrete matrix/column-parity equalities use native evaluation, as do
the existing BB784 upper-bound certificates; the transport theorem is algebraic.
-/

/-- Inversion in Z/28 × Z/14, with the existing matrix coordinate order. -/
def BB784_invertRow (i : Fin 392) : Fin 392 :=
  let ij : Fin 28 × Fin 14 := finProdFinEquiv.symm i
  finProdFinEquiv (-ij.1, -ij.2)

/-- Exchange the two blocks and invert both cyclic coordinates. -/
def BB784_swapInvert (q : Fin 784) : Fin 784 :=
  q.addCases (fun i => Fin.natAdd 392 (BB784_invertRow i))
    (fun i => Fin.castAdd 392 (BB784_invertRow i))

theorem BB784_invertRow_involutive : Function.Involutive BB784_invertRow := by
  intro i
  simp [BB784_invertRow]

theorem BB784_swapInvert_involutive : Function.Involutive BB784_swapInvert := by
  intro q
  refine Fin.addCases (m := 392) (n := 392) ?_ ?_ q
  · intro i
    simp only [BB784_swapInvert, Fin.addCases_left, Fin.addCases_right,
      show ∀ i, BB784_invertRow (BB784_invertRow i) = i from BB784_invertRow_involutive]
  · intro i
    simp only [BB784_swapInvert, Fin.addCases_left, Fin.addCases_right,
      show ∀ i, BB784_invertRow (BB784_invertRow i) = i from BB784_invertRow_involutive]


theorem BB784_X_to_Z_rows : ∀ i q,
    BB784_X i (BB784_swapInvert q) = BB784_Z (BB784_invertRow i) q := by
  set_option maxHeartbeats 0 in
    set_option maxRecDepth 100000 in
      native_decide

theorem BB784_Z_to_X_rows : ∀ i q,
    BB784_Z i (BB784_swapInvert q) = BB784_X (BB784_invertRow i) q := by
  intro i q
  have h := BB784_X_to_Z_rows (BB784_invertRow i) (BB784_swapInvert q)
  rw [BB784_invertRow_involutive i, BB784_swapInvert_involutive q] at h
  exact h.symm

/-- One proved sector lower bound now suffices for both sectors of BB784. -/
theorem BB784_sector_lower_bound_iff (d : ℕ) :
    DistanceCertificate.SectorLowerBound BB784_X BB784_Z d ↔
    DistanceCertificate.SectorLowerBound BB784_Z BB784_X d := by
  constructor
  · exact SectorPermutation.lower_bound_transport BB784_X BB784_Z BB784_Z BB784_X
      BB784_swapInvert BB784_swapInvert_involutive BB784_invertRow BB784_invertRow
      BB784_X_to_Z_rows BB784_Z_to_X_rows d
  · exact SectorPermutation.lower_bound_transport BB784_Z BB784_X BB784_X BB784_Z
      BB784_swapInvert BB784_swapInvert_involutive BB784_invertRow BB784_invertRow
      BB784_Z_to_X_rows BB784_X_to_Z_rows d

#print axioms BB784_sector_lower_bound_iff

/-- Every column has odd parity. This is the concrete premise for the general
kernel-weight parity lemma, not an assumption about the C++ matrix generator. -/
theorem BB784_X_columns_odd : ∀ q, ∑ i, BB784_X i q = 1 := by
  set_option maxHeartbeats 0 in
    set_option maxRecDepth 100000 in
      native_decide

/-- Excluding weights at most 22 also excludes weight 23. -/
theorem BB784_lower24_of_lower23
    (h : DistanceCertificate.SectorLowerBound BB784_X BB784_Z 23) :
    DistanceCertificate.SectorLowerBound BB784_X BB784_Z 24 := by
  intro x hx hn
  have hge := h x hx hn
  obtain ⟨k, hk⟩ := GrowthSearchBounds.kernel_weight_even
    BB784_X BB784_X_columns_odd x hx
  omega

/-- The remaining search obligation is explicitly a one-sector lower bound of
23. This theorem is conditional and is not a completed BB784 distance proof. -/
theorem BB784_distance_eq_24_of_sector_lower23
    (h : DistanceCertificate.SectorLowerBound BB784_X BB784_Z 23) :
    BB784_css.toBSM.distance (by norm_num) = 24 := by
  have hz := BB784_lower24_of_lower23 h
  have hx := (BB784_sector_lower_bound_iff 24).mp hz
  have hl := DistanceCertificate.css_lower_bound BB784_css (d := 24) (by norm_num) hz hx
  exact DistanceCertificate.css_exact_of_z_witness BB784_css hl BB784_upper_witness

#print axioms BB784_lower24_of_lower23
#print axioms BB784_distance_eq_24_of_sector_lower23
