import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! A length-local version of the acyclic nonbacktracking-walk lemma. This is
used to turn collisions in a bounded tree unfolding into short cycles. -/
namespace GrowthSearchShortWalk
open SimpleGraph SimpleGraph.Walk
variable {V : Type*} {G : SimpleGraph V}

theorem isPath_of_no_short_cycle {u v : V} (p : G.Walk u v)
    (chain : List.IsChain (· ≠ ·) p.edges)
    (no_cycle : ∀ a (c : G.Walk a a), c.IsCycle → c.length ≤ p.length → False) :
    p.IsPath := by
  classical
  induction p with
  | nil => simp
  | @cons u' v' w head tail ih =>
    have hcc := List.isChain_cons.mp (edges_cons _ _ ▸ chain)
    have ht : tail.IsPath := ih hcc.2 (fun a c hc hl => no_cycle a c hc (by
      simp only [length_cons]; omega))
    refine cons_isPath_iff head tail |>.mpr ⟨ht, ?_⟩
    rcases tail.length.eq_zero_or_pos with h' | h'
    · simp [nil_iff_support_eq.mp (length_eq_zero_iff.mp h'), head.ne]
    · intro hh
      have hc : (cons head (tail.takeUntil u' hh)).IsCycle := by
        simp only [isCycle_def, isTrail_def, edges_cons, List.nodup_cons, ne_eq,
          reduceCtorEq, not_false_eq_true, support_cons, List.tail_cons, true_and]
        have hnodup : (cons head (tail.takeUntil u' hh)).support.tail.Nodup :=
          tail.isPath_def.mp ht |>.sublist <| List.IsInfix.sublist
            ⟨[], (tail.dropUntil u' hh).support.tail, by simp [← support_append]⟩
        refine ⟨⟨?_, edges_nodup_of_support_nodup hnodup⟩, hnodup⟩
        intro he
        apply hcc.1 s(u', v') ?_ rfl
        rw [← tail.cons_tail_eq (by simp [not_nil_iff_lt_length, h'])]
        have heq := IsPath.mk' hnodup |>.eq_snd_of_mem_edges (Sym2.eq_swap ▸ he)
        simp [heq, snd_takeUntil head.ne]
      apply no_cycle u' _ hc
      simp only [length_cons]
      exact Nat.succ_le_succ (tail.length_takeUntil_le hh)

/-- A nonempty nonbacktracking closed walk contains a cycle no longer than it.
Unlike cycleBypass on a trail, this permits nonconsecutive repeated edges. -/
theorem exists_cycle_of_closed_chain {u : V} (p : G.Walk u u)
    (chain : List.IsChain (· ≠ ·) p.edges) (nonempty : p ≠ .nil) :
    ∃ a, ∃ c : G.Walk a a, c.IsCycle ∧ c.length ≤ p.length := by
  by_contra hn
  push Not at hn
  have hp := isPath_of_no_short_cycle p chain (fun a c hc hl => by have := hn a c hc; omega)
  exact nonempty ((Walk.isPath_iff_eq_nil _).mp hp)

variable {W : Type*} {T : SimpleGraph W}

/-- Neighbor injectivity is sufficient to map a path to a nonbacktracking walk. -/
theorem mapped_path_chain (f : T →g G)
    (local_inj : ∀ v a b, T.Adj v a → T.Adj v b → f a = f b → a = b)
    {u v : W} (p : T.Walk u v) (hp : p.IsPath) :
    List.IsChain (· ≠ ·) (p.map f).edges := by
  induction p with
  | nil => simp
  | @cons u z w h p ih =>
    have hpath := (Walk.cons_isPath_iff h p).mp hp
    cases p with
    | nil => simp
    | @cons z t w h2 tail =>
      simp only [Walk.map_cons, Walk.edges_cons, List.isChain_cons_cons]
      refine ⟨?_, ih hpath.1⟩
      have hne : u ≠ t := by
        intro he
        apply hpath.2
        simp [he]
      have hfne : f u ≠ f t := fun he => hne (local_inj z u t h.symm h2 he)
      simpa [Sym2.eq_iff, (f.map_adj h).ne] using hfne

/-- A locally injective map from a graph with short connecting paths is globally
injective whenever the target has no cycles within the same length bound. -/
theorem injective_of_short_paths (f : T →g G)
    (local_inj : ∀ v a b, T.Adj v a → T.Adj v b → f a = f b → a = b)
    (bound : Nat)
    (paths : ∀ u v, ∃ p : T.Walk u v, p.IsPath ∧ p.length ≤ bound)
    (no_cycle : ∀ a (c : G.Walk a a), c.IsCycle → c.length ≤ bound → False) :
    Function.Injective f := by
  intro u v he
  by_contra hne
  obtain ⟨p, hp, hlen⟩ := paths u v
  let q : G.Walk (f u) (f u) := (p.map f).copy rfl he.symm
  have hq : q.length = p.length := by simp [q]
  have hchain : List.IsChain (· ≠ ·) q.edges := by
    simpa [q] using mapped_path_chain f local_inj p hp
  have hn : q ≠ .nil := by
    intro hz
    have hp0 : p.length = 0 := by rw [← hq, hz]; rfl
    exact hne (p.eq_of_length_eq_zero hp0)
  obtain ⟨a, c, hc, hclen⟩ := exists_cycle_of_closed_chain q hchain hn
  exact no_cycle a c hc (by omega)

end GrowthSearchShortWalk
#print axioms GrowthSearchShortWalk.isPath_of_no_short_cycle
#print axioms GrowthSearchShortWalk.exists_cycle_of_closed_chain

#print axioms GrowthSearchShortWalk.injective_of_short_paths
