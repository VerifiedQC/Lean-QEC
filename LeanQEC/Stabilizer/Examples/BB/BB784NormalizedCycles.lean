import LeanQEC.Stabilizer.Examples.BB.BB784Basepoint
import LeanQEC.Stabilizer.Examples.BB.BB784CycleEnumeration

namespace BB784NormalizedCycles
open GrowthSearchIncidence GrowthSearchBounds CycleEnumeration BB784CycleEnumeration

private theorem matrix_pullback (g : Fin 28 × Fin 14) (r : Fin 392) (q : Fin 784) :
    BB784_Z r ((BB784Basepoint.columns g).symm q) = BB784_Z (BB784Basepoint.rows g r) q := by
  simpa using (BB784Basepoint.matrix g r ((BB784Basepoint.columns g).symm q)).symm

/-- A cycle in a small support can be translated to start at one of the two
block basepoints. No equivariance of enumeration lists is asserted. -/
theorem covers_two_basepoints (x : Fin 784 → ZMod 2)
    (hx : x ∈ LinearMap.ker BB784_Z.toLin') (nonzero : x ≠ 0)
    (small : (support x).card < 30) :
    ∃ g : Fin 28 × Fin 14, ∃ q s, (q = 0 ∨ q = 392) ∧ s ∈ cyclesAt q ∧
      ∀ v ∈ s.bits, v ∈ support (BB784RootSymmetry.move (g, false) x) := by
  obtain ⟨k, hk, hs, c, hch⟩ := BB784Incidence.exists_chordless_incidenceCycle x hx nonzero small
  let I := fun (v : Fin 784) (r : Fin 392) => BB784_Z r v ≠ 0
  let original : IndexedTannerCycle I k :=
    { two_le := by omega
      bits := c.bits
      checks := c.checks
      bits_injective := c.bits_injective
      checks_injective := c.checks_injective
      touches_left := c.touches_left
      touches_right := c.touches_right }
  let first := c.bits ⟨0, by omega⟩
  let g := BB784Basepoint.shift first
  let e := BB784Basepoint.columns g
  let f := BB784Basepoint.rows g
  let d : IndexedTannerCycle I k := original.map e.symm f.symm e.symm.injective f.symm.injective
    (fun v r h => by simpa [I, e, f, BB784Basepoint.matrix_inverse] using h)
  have consecutive : ∀ a b : Fin k, a ≠ b → ∀ r, I (d.bits a) r → I (d.bits b) r →
      a = nextIndex (by omega) b ∨ b = nextIndex (by omega) a := by
    intro a b hne r ha hb
    apply original.shared_check_consecutive_of_restrictions hch.1 hch.2 a b hne (f r)
    · simpa [I, d, IndexedTannerCycle.map, e, matrix_pullback, original, f] using ha
    · simpa [I, d, IndexedTannerCycle.map, e, matrix_pullback, original, f] using hb
  have hg : ∀ i hi, sparseGuard checksAt bitsAt (CycleEnumeration.segment d i hi) = true := by
    intro i hi
    exact (sparseGuard_iff checksAt bitsAt checksAt_iff bitsAt_iff _).mpr
      (segment_noInterior_of_consecutive d consecutive i hi)
  have hm := cycle_mem checksAt bitsAt d hk
    (fun v r h => (checksAt_iff v r).mpr h) (fun v r h => (bitsAt_iff v r).mpr h)
    (sparseGuard checksAt bitsAt) hg 6 (by omega)
  have hfirst : d.bits ⟨0, by omega⟩ = BB784Basepoint.base first := by
    change e.symm first = _
    apply e.injective
    simpa [e, g] using (BB784Basepoint.shift_base first).symm
  refine ⟨g, BB784Basepoint.base first, CycleEnumeration.segment d (k-1) (by omega),
    BB784Basepoint.base_cases first, ?_, ?_⟩
  · have hinit : CycleEnumeration.segment d 0 (by omega) = initial (BB784Basepoint.base first) := by
      simp [CycleEnumeration.segment, initial, hfirst]
    simpa only [hinit, cyclesAt] using hm
  · intro v hv
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hv
    rw [BB784RootSymmetry.mem_support_move, ← BB784Basepoint.columns_eq_coordinate]
    simpa [d, IndexedTannerCycle.map, e, original] using c.in_target ⟨j.val, by omega⟩

end BB784NormalizedCycles
#print axioms BB784NormalizedCycles.covers_two_basepoints
