import LeanQEC.Stabilizer.GrowthSearchTannerWalk
import LeanQEC.Stabilizer.GrowthSearchSupportGraph

namespace GrowthSearchIncidence
open SimpleGraph GrowthSearchBounds
variable {V C : Type*} (I : V → C → Prop)

lemma tanner_adj_color {a b : V ⊕ C} (h : (tannerGraph I).Adj a b) :
    b.isLeft = !a.isLeft := by
  cases a <;> cases b <;> simp_all [tannerGraph]

theorem getVert_color {v : V} {b : V ⊕ C}
    (p : (tannerGraph I).Walk (.inl v) b) (i : Nat) (hi : i ≤ p.length) :
    (p.getVert i).isLeft = decide (Even i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h := tanner_adj_color I (p.adj_getVert_succ (by omega : i < p.length))
    rw [ih (by omega)] at h
    simpa [Nat.even_add_one, ← Nat.not_even_iff_odd] using h

theorem closed_length_even {v : V} (p : (tannerGraph I).Walk (.inl v) (.inl v)) :
    Even p.length := by
  have h := getVert_color I p p.length le_rfl
  simpa using h.symm

lemma exists_even_vertex {v : V} {b : V ⊕ C}
    (p : (tannerGraph I).Walk (.inl v) b) (j : Nat) (hj : 2*j ≤ p.length) :
    ∃ a : V, p.getVert (2*j) = .inl a := by
  have h := getVert_color I p (2*j) hj
  cases he : p.getVert (2*j) with
  | inl a => exact ⟨a, rfl⟩
  | inr c => simp [he] at h

lemma exists_odd_vertex {v : V} {b : V ⊕ C}
    (p : (tannerGraph I).Walk (.inl v) b) (j : Nat) (hj : 2*j+1 ≤ p.length) :
    ∃ c : C, p.getVert (2*j+1) = .inr c := by
  have h := getVert_color I p (2*j+1) hj
  cases he : p.getVert (2*j+1) with
  | inl a => simp [he] at h
  | inr c => exact ⟨c, rfl⟩

def nextIndex {k : Nat} (hk : 0 < k) (j : Fin k) : Fin k :=
  ⟨(j.val+1)%k, Nat.mod_lt _ hk⟩

/-- The alternating indexing of a genuine bipartite cycle. Four-edge cycles
are allowed here; linear incidence will exclude them in a separate theorem. -/
structure IndexedTannerCycle (k : Nat) where
  two_le : 2 ≤ k
  bits : Fin k → V
  checks : Fin k → C
  bits_injective : Function.Injective bits
  checks_injective : Function.Injective checks
  touches_left : ∀ j, I (bits j) (checks j)
  touches_right : ∀ j, I (bits (nextIndex (by omega) j)) (checks j)

theorem index_cycle {v : V} (p : (tannerGraph I).Walk (.inl v) (.inl v))
    (hp : p.IsCycle) : ∃ k, 2*k = p.length ∧ Nonempty (IndexedTannerCycle I k) := by
  classical
  obtain ⟨k, hk⟩ := closed_length_even I p
  have hlen : 2*k = p.length := by omega
  have hk2 : 2 ≤ k := by have := hp.three_le_length; omega
  let bits : Fin k → V := fun j => Classical.choose (exists_even_vertex I p j.val (by omega))
  let checks : Fin k → C := fun j => Classical.choose (exists_odd_vertex I p j.val (by omega))
  have hb (j : Fin k) : p.getVert (2*j.val) = .inl (bits j) :=
    Classical.choose_spec (exists_even_vertex I p j.val (by omega))
  have hc (j : Fin k) : p.getVert (2*j.val+1) = .inr (checks j) :=
    Classical.choose_spec (exists_odd_vertex I p j.val (by omega))
  have hnext (j : Fin k) :
      p.getVert (2*j.val+2) = .inl (bits (nextIndex (by omega) j)) := by
    by_cases h : j.val + 1 < k
    · have hn : (nextIndex (by omega : 0 < k) j).val = j.val+1 := by
        simp [nextIndex, Nat.mod_eq_of_lt h]
      have hh := hb (nextIndex (by omega : 0 < k) j)
      rw [hn] at hh
      convert hh using 1
    · have hj : j.val+1 = k := by omega
      have hn : (nextIndex (by omega : 0 < k) j).val = 0 := by simp [nextIndex, hj]
      have hh := hb (nextIndex (by omega : 0 < k) j)
      rw [hn] at hh
      have he : 2*j.val+2 = p.length := by omega
      rw [he, Walk.getVert_length]
      simpa using hh
  refine ⟨k, hlen, ⟨⟨hk2, bits, checks, ?_, ?_, ?_, ?_⟩⟩⟩
  · intro a b hab
    have he : p.getVert (2*a.val) = p.getVert (2*b.val) := by rw [hb, hb, hab]
    have hh := hp.getVert_injOn' (by simp only [Set.mem_setOf_eq]; omega)
      (by simp only [Set.mem_setOf_eq]; omega) he
    apply Fin.ext
    omega
  · intro a b hab
    have he : p.getVert (2*a.val+1) = p.getVert (2*b.val+1) := by rw [hc, hc, hab]
    have hh := hp.getVert_injOn' (by simp only [Set.mem_setOf_eq]; omega)
      (by simp only [Set.mem_setOf_eq]; omega) he
    apply Fin.ext
    omega
  · intro j
    have ha := p.adj_getVert_succ (by omega : 2*j.val < p.length)
    rw [hb, hc] at ha
    exact ha
  · intro j
    have ha := p.adj_getVert_succ (by omega : 2*j.val+1 < p.length)
    have he : 2*j.val+1+1 = 2*j.val+2 := by omega
    rw [he, hc, hnext] at ha
    exact ha

theorem IndexedTannerCycle.three_le {k : Nat} (c : IndexedTannerCycle I k)
    (hl : LinearIncidence I) : 3 ≤ k := by
  by_contra h
  have hk : k = 2 := by have := c.two_le; omega
  subst k
  have hbits : c.bits 0 ≠ c.bits 1 := fun he => by
    have hh := c.bits_injective he
    exact (by decide : (0 : Fin 2) ≠ 1) hh
  have hr0 : I (c.bits 1) (c.checks 0) := by simpa [nextIndex] using c.touches_right 0
  have hr1 : I (c.bits 0) (c.checks 1) := by simpa [nextIndex] using c.touches_right 1
  have he := hl _ _ hbits _ _ (c.touches_left 0) hr0 hr1 (c.touches_left 1)
  exact (by decide : (0 : Fin 2) ≠ 1) (c.checks_injective he)

variable {n r : Nat}

noncomputable def IndexedTannerCycle.toIncidenceCycle
    (H : Matrix (Fin r) (Fin n) (ZMod 2)) (target : Finset (Fin n))
    (hl : LinearIncidence (fun q i => H i q ≠ 0)) {k : Nat}
    (c : IndexedTannerCycle (fun (v : ↥target) i => H i v.val ≠ 0) k) :
    IncidenceCycle H target k where
  at_least_three := c.three_le _ (by
    intro a b hab i j hai hbi haj hbj
    exact hl a.val b.val (fun he => hab (Subtype.ext he)) i j hai hbi haj hbj)
  bits j := (c.bits j).val
  checks := c.checks
  bits_injective := fun _ _ he => c.bits_injective (Subtype.ext he)
  checks_injective := c.checks_injective
  in_target j := (c.bits j).property
  touches_left := c.touches_left
  touches_right := c.touches_right

/-- A paired-graph cycle gives a check-distinct incidence cycle with no more
bit vertices. All extracted bits belong to the original support by their type. -/
theorem exists_incidenceCycle (H : Matrix (Fin r) (Fin n) (ZMod 2))
    (hl : LinearIncidence (fun q i => H i q ≠ 0))
    (x : Fin n → ZMod 2) (hx : x ∈ LinearMap.ker H.toLin')
    {v : ↥(support x)} (p : (supportGraph H x hx).Walk v v) (hp : p.IsCycle) :
    ∃ k, 3 ≤ k ∧ k ≤ p.length ∧ Nonempty (IncidenceCycle H (support x) k) := by
  obtain ⟨b, hb, hlen⟩ := exists_tanner_cycle
    (fun (v : ↥(support x)) i => H i v.val ≠ 0) (supportPairings H x hx) p hp
  obtain ⟨k, hk, ⟨c⟩⟩ := index_cycle _ b hb
  let result := c.toIncidenceCycle H (support x) hl
  have hkbound : 2*k ≤ 2*p.length := hk ▸ hlen
  exact ⟨k, result.at_least_three, Nat.le_of_mul_le_mul_left hkbound (by decide), ⟨result⟩⟩

end GrowthSearchIncidence
#print axioms GrowthSearchIncidence.index_cycle


#print axioms GrowthSearchIncidence.IndexedTannerCycle.three_le
#print axioms GrowthSearchIncidence.exists_incidenceCycle
