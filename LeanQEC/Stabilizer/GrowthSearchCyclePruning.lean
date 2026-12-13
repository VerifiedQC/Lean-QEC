import LeanQEC.Stabilizer.GrowthSearchCycleEnumeration
import LeanQEC.Stabilizer.GrowthSearchChordless

namespace GrowthSearchIncidence
variable {V C : Type*} {I : V → C → Prop}

/-- In a shortest small incidence cycle, sharing any check forces consecutive
positions. This includes checks absent from the chosen cycle enumeration. -/
theorem IndexedTannerCycle.shared_check_consecutive_of_restrictions {k : Nat}
    (c : IndexedTannerCycle I k)
    (used : ∀ a b, I (c.bits b) (c.checks a) →
      b = a ∨ b = nextIndex (by have := c.two_le; omega) a)
    (outside : ∀ z, (∀ j, z ≠ c.checks j) → ∀ a b,
      I (c.bits a) z → I (c.bits b) z → a = b)
    (a b : Fin k) (hne : a ≠ b) (z : C) (ha : I (c.bits a) z) (hb : I (c.bits b) z) :
    a = nextIndex (by have := c.two_le; omega) b ∨ b = nextIndex (by have := c.two_le; omega) a := by
  classical
  by_cases hz : ∃ t, z = c.checks t
  · obtain ⟨t, rfl⟩ := hz
    have h1 := used t a ha
    have h2 := used t b hb
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact False.elim (hne (h1.trans h2.symm))
    · exact Or.inr (h1 ▸ h2)
    · exact Or.inl (h2 ▸ h1)
    · exact False.elim (hne (h1.trans h2.symm))
  · have fresh : ∀ t, z ≠ c.checks t := fun t he => hz ⟨t, he⟩
    exact False.elim (hne (outside z fresh a b ha hb))

theorem IndexedTannerCycle.shared_check_consecutive {k : Nat}
    (c : IndexedTannerCycle I k) (hk : 3 ≤ k) (hs : k ≤ 7) (hm : c.Minimal)
    (a b : Fin k) (hne : a ≠ b) (z : C) (ha : I (c.bits a) z) (hb : I (c.bits b) z) :
    a = nextIndex (by omega) b ∨ b = nextIndex (by omega) a :=
  c.shared_check_consecutive_of_restrictions
    (c.used_check_only_neighbors hk hs hm) (c.outside_check_at_most_one hk hs hm) a b hne z ha hb

namespace CycleEnumeration
/-- A new endpoint must not share a check with strict interior vertices other
than its immediate predecessor. The first vertex is reserved for loop closure. -/
def NoInterior (I : V → C → Prop) (s : Trace V C) : Prop :=
  ∀ j : Fin s.bits.length, 1 ≤ j.val → j.val + 2 < s.bits.length →
    ∀ r, ¬ (I s.current r ∧ I s.bits[j] r)

instance [Fintype C] [DecidableRel I] (s : Trace V C) : Decidable (NoInterior I s) := by
  unfold NoInterior
  infer_instance

def interiorGuard (I : V → C → Prop) [Fintype C] [DecidableRel I] (s : Trace V C) : Bool := decide (NoInterior I s)

theorem segment_noInterior_of_consecutive {k : Nat} (c : IndexedTannerCycle I k)
    (consecutive : ∀ a b : Fin k, a ≠ b → ∀ z, I (c.bits a) z → I (c.bits b) z →
      a = nextIndex (by have := c.two_le; omega) b ∨
      b = nextIndex (by have := c.two_le; omega) a)
    (i : Nat) (hi : i < k) :
    NoInterior I (segment c i hi) := by
  intro j hj hji r he
  have hjlt : j.val < i+1 := by simpa [segment] using j.isLt
  have hjgap : j.val+1 < i := by simp only [segment, List.length_ofFn] at hji; omega
  have hrel : I (c.bits ⟨i, hi⟩) r ∧ I (c.bits ⟨j.val, by omega⟩) r := by
    change I (c.bits ⟨i, hi⟩) r ∧
      I ((List.ofFn (fun t : Fin (i+1) => c.bits ⟨t.val, by omega⟩))[j.val]) r at he
    simpa only [List.getElem_ofFn] using he
  have hne : (⟨i, hi⟩ : Fin k) ≠ ⟨j.val, by omega⟩ := by intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
  have hh := consecutive _ _ hne r hrel.1 hrel.2
  rcases hh with hh | hh
  · have hv := congrArg Fin.val hh
    simp only [nextIndex] at hv
    rw [Nat.mod_eq_of_lt (by omega : j.val+1 < k)] at hv
    omega
  · have hv := congrArg Fin.val hh
    simp only [nextIndex] at hv
    by_cases hnext : i+1 < k
    · rw [Nat.mod_eq_of_lt hnext] at hv
      omega
    · have heq : i+1 = k := by omega
      simp [heq] at hv
      omega

theorem segment_noInterior {k : Nat} (c : IndexedTannerCycle I k)
    (hk : 3 ≤ k) (hs : k ≤ 7) (hm : c.Minimal) (i : Nat) (hi : i < k) :
    NoInterior I (segment c i hi) :=
  segment_noInterior_of_consecutive c (c.shared_check_consecutive hk hs hm) i hi

theorem segment_guard [Fintype C] [DecidableRel I] {k : Nat} (c : IndexedTannerCycle I k)
    (hk : 3 ≤ k) (hs : k ≤ 7) (hm : c.Minimal) (i : Nat) (hi : i < k) :
    interiorGuard I (segment c i hi) = true := by
  exact decide_eq_true (segment_noInterior c hk hs hm i hi)

/-- The actual interior-check pruning preserves every shortest 3–7 bit cycle. -/
theorem minimal_cycle_mem [DecidableEq V] [DecidableEq C] [Fintype C] [DecidableRel I]
    (checksAt : V → List C) (bitsAt : C → List V)
    {k : Nat} (c : IndexedTannerCycle I k) (hk : 3 ≤ k) (hs : k ≤ 7) (hm : c.Minimal)
    (hc : ∀ v r, I v r → r ∈ checksAt v) (hb : ∀ v r, I v r → v ∈ bitsAt r) :
    segment c (k-1) (by omega) ∈ cycles checksAt bitsAt (interiorGuard I) 6
      (segment c 0 (by omega)) := by
  exact cycle_mem checksAt bitsAt c hk hc hb (interiorGuard I)
    (segment_guard c hk hs hm) 6 (by omega)

/-- Sparse executable form: inspect only checks incident to the new endpoint. -/
def sparseGuard [DecidableEq V] (checksAt : V → List C) (bitsAt : C → List V)
    (s : Trace V C) : Bool :=
  (checksAt s.current).all fun r => decide (∀ j : Fin s.bits.length,
    1 ≤ j.val → j.val+2 < s.bits.length → s.bits[j] ∉ bitsAt r)

theorem sparseGuard_iff [DecidableEq V]
    (checksAt : V → List C) (bitsAt : C → List V)
    (hc : ∀ v r, r ∈ checksAt v ↔ I v r) (hb : ∀ v r, v ∈ bitsAt r ↔ I v r)
    (s : Trace V C) : sparseGuard checksAt bitsAt s = true ↔ NoInterior I s := by
  simp only [sparseGuard, List.all_eq_true, decide_eq_true_eq, NoInterior]
  constructor
  · intro h j hj hgap r he
    exact h r ((hc _ _).mpr he.1) j hj hgap ((hb _ _).mpr he.2)
  · intro h r hr j hj hgap hv
    exact h j hj hgap r ⟨(hc _ _).mp hr, (hb _ _).mp hv⟩

theorem minimal_cycle_mem_sparse [DecidableEq V] [DecidableEq C]
    (checksAt : V → List C) (bitsAt : C → List V)
    {k : Nat} (c : IndexedTannerCycle I k) (hk : 3 ≤ k) (hs : k ≤ 7) (hm : c.Minimal)
    (hc : ∀ v r, r ∈ checksAt v ↔ I v r) (hb : ∀ v r, v ∈ bitsAt r ↔ I v r) :
    segment c (k-1) (by omega) ∈ cycles checksAt bitsAt (sparseGuard checksAt bitsAt) 6
      (segment c 0 (by omega)) := by
  apply cycle_mem checksAt bitsAt c hk (fun v r h => (hc v r).mpr h)
    (fun v r h => (hb v r).mpr h) (sparseGuard checksAt bitsAt) _ 6 (by omega)
  intro i hi
  exact (sparseGuard_iff checksAt bitsAt hc hb _).mpr (segment_noInterior c hk hs hm i hi)

end CycleEnumeration
end GrowthSearchIncidence
#print axioms GrowthSearchIncidence.CycleEnumeration.minimal_cycle_mem
#print axioms GrowthSearchIncidence.CycleEnumeration.minimal_cycle_mem_sparse
