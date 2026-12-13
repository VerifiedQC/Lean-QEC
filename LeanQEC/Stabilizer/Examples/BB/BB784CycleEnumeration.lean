import LeanQEC.Stabilizer.Examples.BB.BB784Chordless
import LeanQEC.Stabilizer.GrowthSearchCyclePruning

/-! Executable sparse cycle enumeration with proved containment of a cycle in
every small nonzero kernel support. Fixed-start symmetry reduction and matching
the archived canonical roots are separate obligations. -/
namespace BB784CycleEnumeration
open GrowthSearchIncidence GrowthSearchBounds CycleEnumeration

def checksAt := BB784SparseInput.tables.checkIncident
def bitsAt := BB784SparseInput.tables.rowBits

def initial (q : Fin 784) : Trace (Fin 784) (Fin 392) := ⟨q, q, [q], []⟩
def cyclesAt (q : Fin 784) : List (Trace (Fin 784) (Fin 392)) :=
  cycles checksAt bitsAt (sparseGuard checksAt bitsAt) 6 (initial q)

theorem checksAt_iff (q : Fin 784) (r : Fin 392) : r ∈ checksAt q ↔ BB784_Z r q ≠ 0 :=
  BB784Incidence.incident_iff q r

theorem bitsAt_iff (q : Fin 784) (r : Fin 392) : q ∈ bitsAt r ↔ BB784_Z r q ≠ 0 := by
  have hv := congrFun (congrFun BB784SparseInput.rows_eq_Z r) q
  rw [← hv]
  simp [bitsAt, BB784SparseInput.tables_correct.1 r, GrowthSearchMask.vector]

theorem covers_small_support (x : Fin 784 → ZMod 2)
    (hx : x ∈ LinearMap.ker BB784_Z.toLin') (nonzero : x ≠ 0)
    (small : (support x).card < 30) :
    ∃ q s, s ∈ cyclesAt q ∧ 3 ≤ s.bits.length ∧ s.bits.length ≤ 7 ∧
      ∀ v ∈ s.bits, v ∈ support x := by
  obtain ⟨k, hk, hs, c, hch⟩ := BB784Incidence.exists_chordless_incidenceCycle x hx nonzero small
  let I := fun (v : Fin 784) (r : Fin 392) => BB784_Z r v ≠ 0
  let d : IndexedTannerCycle I k :=
    { two_le := by omega
      bits := c.bits
      checks := c.checks
      bits_injective := c.bits_injective
      checks_injective := c.checks_injective
      touches_left := c.touches_left
      touches_right := c.touches_right }
  have hg : ∀ i hi, sparseGuard checksAt bitsAt (CycleEnumeration.segment d i hi) = true := by
    intro i hi
    apply (sparseGuard_iff checksAt bitsAt checksAt_iff bitsAt_iff _).mpr
    apply segment_noInterior_of_consecutive d _ i hi
    exact d.shared_check_consecutive_of_restrictions hch.1 hch.2
  have hm := cycle_mem checksAt bitsAt d hk
    (fun v r h => (checksAt_iff v r).mpr h) (fun v r h => (bitsAt_iff v r).mpr h)
    (sparseGuard checksAt bitsAt) hg 6 (by omega)
  refine ⟨c.bits ⟨0, by omega⟩, CycleEnumeration.segment d (k-1) (by omega), ?_, ?_, ?_, ?_⟩
  · simpa [cyclesAt, initial, CycleEnumeration.segment, d] using hm
  · simp only [CycleEnumeration.segment, List.length_ofFn]; omega
  · simp only [CycleEnumeration.segment, List.length_ofFn]; omega
  · intro v hv
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hv
    exact c.in_target _

end BB784CycleEnumeration
#print axioms BB784CycleEnumeration.covers_small_support
