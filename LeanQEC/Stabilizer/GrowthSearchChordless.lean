import LeanQEC.Stabilizer.GrowthSearchCycleShortcutData

namespace GrowthSearchIncidence
variable {V C : Type*} {I : V → C → Prop}

/-- Transport an indexed cycle along injective vertex maps. -/
def IndexedTannerCycle.map {V' C' : Type*} {J : V' → C' → Prop} {l : Nat}
    (d : IndexedTannerCycle J l) (f : V' → V) (g : C' → C)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (edges : ∀ v c, J v c → I (f v) (g c)) : IndexedTannerCycle I l where
  two_le := d.two_le
  bits := f ∘ d.bits
  checks := g ∘ d.checks
  bits_injective := hf.comp d.bits_injective
  checks_injective := hg.comp d.checks_injective
  touches_left j := edges _ _ (d.touches_left j)
  touches_right j := edges _ _ (d.touches_right j)

/-- Minimality is among cycles in the same incidence relation, hence in the same
support when its bit type is a support subtype. -/
def IndexedTannerCycle.Minimal {k : Nat} (_c : IndexedTannerCycle I k) : Prop :=
  ∀ l, IndexedTannerCycle I l → k ≤ l

theorem IndexedTannerCycle.used_check_only_neighbors {k : Nat}
    (c : IndexedTannerCycle I k) (hk : 3 ≤ k) (hsmall : k ≤ 7)
    (minimal : c.Minimal) (a b : Fin k) (hb : I (c.bits b) (c.checks a)) :
    b = a ∨ b = nextIndex (by omega) a := by
  by_contra hn
  have hn' : b.val ≠ a.val ∧ b.val ≠ (a.val+1)%k := by
    constructor
    · intro he; exact hn (Or.inl (Fin.ext he))
    · intro he; exact hn (Or.inr (Fin.ext he))
  let kk : Fin 8 := ⟨k, by omega⟩
  let aa : Fin 8 := ⟨a.val, by omega⟩
  let bb : Fin 8 := ⟨b.val, by omega⟩
  obtain ⟨hv, hl⟩ := used_checked kk aa bb hk a.isLt b.isLt hn'
  let d := (usedWitness kk aa bb).toCycle (usedPattern k a.val b.val) hv
  have edge : ∀ v z, usedPattern k a.val b.val v z → I (c.bits v) (c.checks z) := by
    intro v z he
    rcases he with he | he | ⟨ha, hv⟩
    · have : v = z := Fin.ext he
      subst v
      exact c.touches_left z
    · have : v = nextIndex (by omega : 0 < k) z := Fin.ext he
      rw [this]
      exact c.touches_right z
    · have : z = a := Fin.ext ha
      have : v = b := Fin.ext hv
      simp_all
  have hm := minimal _ (d.map c.bits c.checks c.bits_injective c.checks_injective edge)
  change _ < k at hl
  omega

/-- Add one fresh check to the check enumeration. -/
def extendedCheck {k : Nat} (c : Fin k → C) (z : C) (j : Fin (k+1)) : C :=
  if h : j.val < k then c ⟨j.val, h⟩ else z

theorem extendedCheck_injective {k : Nat} (c : Fin k → C) (hc : Function.Injective c)
    (z : C) (fresh : ∀ j, z ≠ c j) : Function.Injective (extendedCheck c z) := by
  intro a b he
  unfold extendedCheck at he
  split at he <;> split at he
  · exact Fin.ext (congrArg (fun x : Fin k => x.val) (hc he))
  · exact False.elim (fresh _ he.symm)
  · exact False.elim (fresh _ he)
  · apply Fin.ext; omega

theorem IndexedTannerCycle.outside_check_at_most_one {k : Nat}
    (c : IndexedTannerCycle I k) (hk : 3 ≤ k) (hsmall : k ≤ 7)
    (minimal : c.Minimal) (z : C) (fresh : ∀ j, z ≠ c.checks j)
    (a b : Fin k) (ha : I (c.bits a) z) (hb : I (c.bits b) z) : a = b := by
  by_contra hn
  let kk : Fin 8 := ⟨k, by omega⟩
  let aa : Fin 8 := ⟨a.val, by omega⟩
  let bb : Fin 8 := ⟨b.val, by omega⟩
  have hab : aa ≠ bb := fun he => hn (Fin.ext (congrArg (fun x : Fin 8 => x.val) he))
  obtain ⟨hv, hl⟩ := outside_checked kk aa bb hk a.isLt b.isLt hab
  let d := (outsideWitness kk aa bb).toCycle (outsidePattern k a.val b.val) hv
  have edge : ∀ v t, outsidePattern k a.val b.val v t →
      I (c.bits v) (extendedCheck c.checks z t) := by
    intro v t he
    rcases he with ⟨ht, he | he⟩ | ⟨ht, he | he⟩
    · have hv : v = ⟨t.val, ht⟩ := Fin.ext he
      simpa [extendedCheck, ht, hv] using c.touches_left ⟨t.val, ht⟩
    · have hv : v = nextIndex (by omega : 0 < k) ⟨t.val, ht⟩ := Fin.ext he
      simpa [extendedCheck, ht, hv] using c.touches_right ⟨t.val, ht⟩
    · have hv : v = a := Fin.ext he
      simpa [extendedCheck, ht, hv] using ha
    · have hv : v = b := Fin.ext he
      simpa [extendedCheck, ht, hv] using hb
  have hm := minimal _ (d.map c.bits (extendedCheck c.checks z) c.bits_injective
    (extendedCheck_injective c.checks c.checks_injective z fresh) edge)
  change _ < k at hl
  omega

/-- Choose a shortest cycle without assuming a finite ambient graph. -/
theorem IndexedTannerCycle.exists_minimal {k : Nat} (c : IndexedTannerCycle I k) :
    ∃ l, l ≤ k ∧ ∃ d : IndexedTannerCycle I l, d.Minimal := by
  classical
  have hex : ∃ l, Nonempty (IndexedTannerCycle I l) := ⟨k, ⟨c⟩⟩
  obtain ⟨d⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex, Nat.find_min' hex ⟨c⟩, d, ?_⟩
  intro l e
  exact Nat.find_min' hex ⟨e⟩

end GrowthSearchIncidence
#print axioms GrowthSearchIncidence.IndexedTannerCycle.exists_minimal
#print axioms GrowthSearchIncidence.IndexedTannerCycle.used_check_only_neighbors
#print axioms GrowthSearchIncidence.IndexedTannerCycle.outside_check_at_most_one
