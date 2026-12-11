import LeanQEC.Stabilizer.GrowthSearchMooreTree
import Mathlib.Combinatorics.SimpleGraph.Finite

/-! The cubic Moore bound at girth eight, via a locally injective map from
an explicit 30-vertex tree of diameter seven. -/
namespace GrowthSearchMoore
open SimpleGraph

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem exists_branch (degree : ∀ v, 3 ≤ G.degree v) :
    ∃ branch : V → V → Fin 2 → V,
      (∀ v prev i, G.Adj v (branch v prev i)) ∧
      (∀ v prev i, branch v prev i ≠ prev) ∧
      (∀ v prev, branch v prev 0 ≠ branch v prev 1) := by
  classical
  have pair : ∀ v prev, ∃ a b : V,
      G.Adj v a ∧ G.Adj v b ∧ a ≠ prev ∧ b ≠ prev ∧ a ≠ b := by
    intro v prev
    have hd := degree v
    have he := Finset.pred_card_le_card_erase (s := G.neighborFinset v) (a := prev)
    have hc : 1 < ((G.neighborFinset v).erase prev).card := by
      change 3 ≤ (G.neighborFinset v).card at hd
      omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hc
    simp only [Finset.mem_erase, mem_neighborFinset] at ha hb
    exact ⟨a, b, ha.2, hb.2, ha.1, hb.1, hab⟩
  choose a b ha hb hna hnb hab using pair
  refine ⟨fun v prev i => if i = 0 then a v prev else b v prev, ?_, ?_, ?_⟩
  · intro v prev i; dsimp only; split <;> simp_all
  · intro v prev i; dsimp only; split <;> simp_all
  · intro v prev; simpa using hab v prev

theorem card_ge_thirty [Nonempty V] (degree : ∀ v, 3 ≤ G.degree v)
    (no_cycle : ∀ a (c : G.Walk a a), c.IsCycle → c.length ≤ 7 → False) :
    30 ≤ Fintype.card V := by
  classical
  obtain ⟨branch, ha, hn, hd⟩ := exists_branch G degree
  let a : V := Classical.arbitrary V
  let b := branch a a 0
  have hab : G.Adj a b := ha a a 0
  let f : GrowthSearchMooreTree.tree →g G :=
    { toFun := GrowthSearchMooreTree.treeMap a b branch
      map_rel' := by
        intro u v huv
        exact List.forall_iff_forall_mem.mp
          (GrowthSearchMooreTree.map_neighbors G a b hab branch ha u) v huv }
  have local_inj : ∀ u v w, GrowthSearchMooreTree.tree.Adj u v →
      GrowthSearchMooreTree.tree.Adj u w → f v = f w → v = w := by
    intro u v w hv hw he
    exact (List.nodup_map_iff_inj_on (GrowthSearchMooreTree.neighbors_nodup u)).mp
      (GrowthSearchMooreTree.map_neighbors_nodup a b branch hn hd u) v hv w hw he
  have hi := GrowthSearchShortWalk.injective_of_short_paths f local_inj 7
    GrowthSearchMooreTree.short_paths no_cycle
  simpa using Fintype.card_le_of_injective f hi

theorem exists_short_cycle [Nonempty V] (degree : ∀ v, 3 ≤ G.degree v)
    (small : Fintype.card V < 30) :
    ∃ a, ∃ c : G.Walk a a, c.IsCycle ∧ c.length ≤ 7 := by
  by_contra hn
  push Not at hn
  have hc := card_ge_thirty G degree (fun a c hp hl => by have := hn a c hp; omega)
  omega

end GrowthSearchMoore
#print axioms GrowthSearchMoore.card_ge_thirty
#print axioms GrowthSearchMoore.exists_short_cycle
