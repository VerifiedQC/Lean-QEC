import LeanQEC.Stabilizer.GrowthSearchPairingGraph
import Mathlib.Combinatorics.SimpleGraph.Paths

/-! Lift paired-graph walks into the bit/check bipartite graph. Edge uniqueness
is retained even when a check label occurs more than once along a walk. -/
namespace GrowthSearchIncidence
open SimpleGraph
variable {V C : Type*}

noncomputable def tannerGraph (I : V → C → Prop) : SimpleGraph (V ⊕ C) where
  Adj a b := match a, b with
    | .inl v, .inr c => I v c
    | .inr c, .inl v => I v c
    | _, _ => False
  symm := by intro a b; cases a <;> cases b <;> simp
  loopless := ⟨by intro a; cases a <;> simp⟩

variable (I : V → C → Prop) (ps : ∀ c, Pairing {v // I v c})

noncomputable def edgeCheck {v w : V} (h : (pairedGraph I ps).Adj v w) : C :=
  Classical.choose h

lemma edgeCheck_left {v w : V} (h : (pairedGraph I ps).Adj v w) : I v (edgeCheck I ps h) :=
  Classical.choose (Classical.choose_spec h)

lemma edgeCheck_mate {v w : V} (h : (pairedGraph I ps).Adj v w) :
    ((ps (edgeCheck I ps h)).mate ⟨v, edgeCheck_left I ps h⟩).val = w :=
  Classical.choose_spec (Classical.choose_spec h)

lemma edgeCheck_right {v w : V} (h : (pairedGraph I ps).Adj v w) : I w (edgeCheck I ps h) := by
  exact (congrArg (fun z => I z (edgeCheck I ps h)) (edgeCheck_mate I ps h)).mp
    ((ps (edgeCheck I ps h)).mate ⟨v, edgeCheck_left I ps h⟩).property

lemma edgeCheck_mate_reverse {v w : V} (h : (pairedGraph I ps).Adj v w) :
    ((ps (edgeCheck I ps h)).mate ⟨w, edgeCheck_right I ps h⟩).val = v := by
  have he : (ps (edgeCheck I ps h)).mate ⟨v, edgeCheck_left I ps h⟩ =
      ⟨w, edgeCheck_right I ps h⟩ := Subtype.ext (edgeCheck_mate I ps h)
  rw [← he]
  exact congrArg Subtype.val ((ps _).involutive _)

noncomputable def liftWalk {v w : V} : (pairedGraph I ps).Walk v w →
    (tannerGraph I).Walk (.inl v) (.inl w)
  | .nil => .nil
  | .cons h p => .cons
      (show (tannerGraph I).Adj (.inl _) (.inr (edgeCheck I ps h)) from edgeCheck_left I ps h)
      (.cons (show (tannerGraph I).Adj (.inr (edgeCheck I ps h)) (.inl _) from
        edgeCheck_right I ps h) (liftWalk p))

theorem liftWalk_length {v w : V} (p : (pairedGraph I ps).Walk v w) :
    (liftWalk I ps p).length = 2 * p.length := by
  induction p with
  | nil => rfl
  | cons h p ih => simp only [liftWalk, Walk.length_cons, ih]; omega

/-- An incidence edge on a lifted walk determines its original paired edge. -/
theorem incidence_mem_lift {v w : V} (p : (pairedGraph I ps).Walk v w)
    (a : V) (c : C)
    (hm : s(Sum.inl a, Sum.inr c) ∈ (liftWalk I ps p).edges) :
    ∃ hi : I a c, s(a, ((ps c).mate ⟨a, hi⟩).val) ∈ p.edges := by
  induction p with
  | nil => simp [liftWalk] at hm
  | @cons u z w h p ih =>
    simp only [liftWalk, Walk.edges_cons, List.mem_cons] at hm
    rcases hm with hm | hm | hm
    · have he : a = u ∧ c = edgeCheck I ps h := by
        simpa [Sym2.eq_iff] using hm
      rcases he with ⟨rfl, rfl⟩
      refine ⟨edgeCheck_left I ps h, ?_⟩
      simp [edgeCheck_mate]
    · have he : a = z ∧ c = edgeCheck I ps h := by
        simpa [Sym2.eq_iff, and_comm] using hm
      rcases he with ⟨rfl, rfl⟩
      refine ⟨edgeCheck_right I ps h, ?_⟩
      simp [edgeCheck_mate_reverse, Sym2.eq_swap]
    · obtain ⟨hi, he⟩ := ih hm
      exact ⟨hi, by simp only [Walk.edges_cons, List.mem_cons]; exact Or.inr he⟩

theorem liftWalk_isTrail {v w : V} (p : (pairedGraph I ps).Walk v w)
    (hp : p.IsTrail) : (liftWalk I ps p).IsTrail := by
  induction p with
  | nil => simp [liftWalk]
  | @cons u z w h p ih =>
    have hh := hp
    simp only [Walk.isTrail_cons] at hh
    obtain ⟨ht, hn⟩ := hh
    have hfirst : s(Sum.inl u, Sum.inr (edgeCheck I ps h)) ∉ (liftWalk I ps p).edges := by
      intro hm
      obtain ⟨hi, he⟩ := incidence_mem_lift I ps p u _ hm
      rw [edgeCheck_mate I ps h] at he
      exact hn he
    have hsecond : s(Sum.inr (edgeCheck I ps h), Sum.inl z) ∉ (liftWalk I ps p).edges := by
      intro hm
      have hm' : s(Sum.inl z, Sum.inr (edgeCheck I ps h)) ∈ (liftWalk I ps p).edges := by
        simpa only [Sym2.eq_swap] using hm
      obtain ⟨hi, he⟩ := incidence_mem_lift I ps p z _ hm'
      rw [edgeCheck_mate_reverse I ps h] at he
      exact hn (by simpa only [Sym2.eq_swap] using he)
    apply Walk.IsTrail.cons
    · exact (ih ht).cons _ hsecond
    · simp only [Walk.edges_cons, List.mem_cons, not_or]
      refine ⟨?_, hfirst⟩
      simpa [Sym2.eq_iff] using h.ne

/-- Bypass repeated check vertices in the lifted closed trail. The resulting
bipartite cycle is no longer than twice the original paired-graph cycle. -/
theorem exists_tanner_cycle {v : V} (p : (pairedGraph I ps).Walk v v)
    (hp : p.IsCycle) :
    ∃ c : (tannerGraph I).Walk (.inl v) (.inl v), c.IsCycle ∧ c.length ≤ 2 * p.length := by
  classical
  let w := liftWalk I ps p
  have ht : w.IsTrail := liftWalk_isTrail I ps p hp.isTrail
  have hn : w ≠ .nil := by
    intro he
    have hl := liftWalk_length I ps p
    have hz : w.length = 0 := by rw [he]; rfl
    have hp3 := hp.three_le_length
    change w.length = _ at hl
    omega
  refine ⟨w.cycleBypass, ht.isCycle_cycleBypass hn, ?_⟩
  have hb : w.cycleBypass.length ≤ w.length := by
    cases w with
    | nil => exact le_rfl
    | cons h tail =>
      simp only [Walk.cycleBypass, Walk.length_cons]
      exact Nat.succ_le_succ tail.length_bypass_le
  exact hb.trans_eq (liftWalk_length I ps p)

end GrowthSearchIncidence
#print axioms GrowthSearchIncidence.liftWalk_isTrail
#print axioms GrowthSearchIncidence.exists_tanner_cycle
