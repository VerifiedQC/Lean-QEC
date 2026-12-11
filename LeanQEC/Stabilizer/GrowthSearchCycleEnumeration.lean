import LeanQEC.Stabilizer.GrowthSearchTannerCycle

/-! Finite alternating-path enumeration. Completeness is independent of the
order and multiplicity of the incidence lists. Optional segment pruning must be
justified on the cycle being covered. -/
namespace GrowthSearchIncidence
namespace CycleEnumeration
variable {V C : Type*} [DecidableEq V] [DecidableEq C]

structure Trace (V C : Type*) where
  start : V
  current : V
  bits : List V
  checks : List C

variable (checksAt : V → List C) (bitsAt : C → List V)

def extend (s : Trace V C) (r : C) (q : V) : Trace V C :=
  ⟨s.start, q, s.bits ++ [q], s.checks ++ [r]⟩

def children (guard : Trace V C → Bool) (s : Trace V C) : List (Trace V C) :=
  (checksAt s.current).flatMap fun r =>
    if r ∈ s.checks then [] else
    (bitsAt r).filterMap fun q =>
      if q ∈ s.bits then none else
      let t := extend s r q
      if guard t then some t else none

def enumerate (guard : Trace V C → Bool) : Nat → Trace V C → List (Trace V C)
  | 0, s => [s]
  | fuel+1, s => s :: (children checksAt bitsAt guard s).flatMap (enumerate guard fuel)

def closes (s : Trace V C) : Bool :=
  decide (3 ≤ s.bits.length) && (checksAt s.current).any
    (fun r => decide (r ∉ s.checks ∧ s.start ∈ bitsAt r))

def cycles (guard : Trace V C → Bool) (fuel : Nat) (s : Trace V C) : List (Trace V C) :=
  (enumerate checksAt bitsAt guard fuel s).filter (closes checksAt bitsAt)

theorem extend_mem_children (guard : Trace V C → Bool) (s : Trace V C) (r : C) (q : V)
    (hr : r ∈ checksAt s.current) (hq : q ∈ bitsAt r)
    (freshR : r ∉ s.checks) (freshQ : q ∉ s.bits) (hg : guard (extend s r q) = true) :
    extend s r q ∈ children checksAt bitsAt guard s := by
  apply List.mem_flatMap.mpr
  refine ⟨r, hr, ?_⟩
  simp only [freshR, ↓reduceIte]
  apply List.mem_filterMap.mpr
  exact ⟨q, hq, by simp [freshQ, hg]⟩

inductive Steps (next : Trace V C → List (Trace V C)) : Nat → Trace V C → Trace V C → Prop
  | refl (s) : Steps next 0 s s
  | cons {n s t u} : t ∈ next s → Steps next n t u → Steps next (n+1) s u

theorem Steps.append_one {next : Trace V C → List (Trace V C)} {n s t u}
    (h : Steps next n s t) (hu : u ∈ next t) : Steps next (n+1) s u := by
  induction h with
  | refl => exact .cons hu (.refl _)
  | cons hx ht ih => exact .cons hx (ih hu)

theorem Steps.mem_enumerate {guard : Trace V C → Bool} {n s t}
    (h : Steps (children checksAt bitsAt guard) n s t) (fuel : Nat) (hf : n ≤ fuel) :
    t ∈ enumerate checksAt bitsAt guard fuel s := by
  induction h generalizing fuel with
  | refl => cases fuel <;> simp [enumerate]
  | @cons n s t u ht hu ih =>
    cases fuel with
    | zero => omega
    | succ f =>
      simp only [enumerate, List.mem_cons]
      exact Or.inr (List.mem_flatMap.mpr ⟨t, ht, ih f (by omega)⟩)

variable {I : V → C → Prop} {k : Nat}

def segment (c : IndexedTannerCycle I k) (i : Nat) (hi : i < k) : Trace V C :=
  ⟨c.bits ⟨0, by omega⟩, c.bits ⟨i, hi⟩,
    List.ofFn (fun j : Fin (i+1) => c.bits ⟨j.val, by omega⟩),
    List.ofFn (fun j : Fin i => c.checks ⟨j.val, by omega⟩)⟩

theorem prefix_extend (c : IndexedTannerCycle I k) (i : Nat) (hi : i+1 < k) :
    extend (segment c i (by omega)) (c.checks ⟨i, by omega⟩) (c.bits ⟨i+1, hi⟩) =
      segment c (i+1) hi := by
  simp only [extend, segment]
  congr 1
  · simpa [List.concat_eq_append] using
      (List.ofFn_succ' (fun j : Fin (i+2) => c.bits ⟨j.val, by omega⟩)).symm
  · simpa [List.concat_eq_append] using
      (List.ofFn_succ' (fun j : Fin (i+1) => c.checks ⟨j.val, by omega⟩)).symm

theorem prefix_step (c : IndexedTannerCycle I k)
    (hc : ∀ v r, I v r → r ∈ checksAt v) (hb : ∀ v r, I v r → v ∈ bitsAt r)
    (guard : Trace V C → Bool) (i : Nat) (hi : i+1 < k)
    (hg : guard (segment c (i+1) hi) = true) :
    segment c (i+1) hi ∈ children checksAt bitsAt guard (segment c i (by omega)) := by
  rw [← prefix_extend c i hi] at hg ⊢
  apply extend_mem_children checksAt bitsAt guard
  · exact hc _ _ (c.touches_left ⟨i, by omega⟩)
  · have he : nextIndex (by omega : 0 < k) ⟨i, by omega⟩ = ⟨i+1, hi⟩ := by
      apply Fin.ext; exact Nat.mod_eq_of_lt hi
    exact hb _ _ (he ▸ c.touches_right ⟨i, by omega⟩)
  · intro hm
    obtain ⟨j, hj⟩ := List.mem_ofFn.mp hm
    have he := congrArg Fin.val (c.checks_injective hj)
    dsimp at he
    have := j.isLt
    omega
  · intro hm
    obtain ⟨j, hj⟩ := List.mem_ofFn.mp hm
    have he := congrArg Fin.val (c.bits_injective hj)
    dsimp at he
    have := j.isLt
    omega
  · exact hg

theorem prefix_steps (c : IndexedTannerCycle I k)
    (hc : ∀ v r, I v r → r ∈ checksAt v) (hb : ∀ v r, I v r → v ∈ bitsAt r)
    (guard : Trace V C → Bool) (hg : ∀ i hi, guard (segment c i hi) = true)
    (i : Nat) (hi : i < k) :
    Steps (children checksAt bitsAt guard) i (segment c 0 (by omega)) (segment c i hi) := by
  induction i with
  | zero => exact .refl _
  | succ i ih =>
    exact (ih (by omega)).append_one (prefix_step checksAt bitsAt c hc hb guard i hi (hg _ _))

theorem prefix_closes (c : IndexedTannerCycle I k) (hk : 3 ≤ k)
    (hc : ∀ v r, I v r → r ∈ checksAt v) (hb : ∀ v r, I v r → v ∈ bitsAt r) :
    closes checksAt bitsAt (segment c (k-1) (by omega)) = true := by
  simp only [closes, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨by simp only [segment, List.length_ofFn]; omega, List.any_eq_true.mpr ?_⟩
  refine ⟨c.checks ⟨k-1, by omega⟩, hc _ _ (c.touches_left _), ?_⟩
  simp only [decide_eq_true_eq]
  constructor
  · intro hm
    obtain ⟨j, hj⟩ := List.mem_ofFn.mp hm
    have he := congrArg Fin.val (c.checks_injective hj)
    dsimp at he
    have := j.isLt
    omega
  · have he : nextIndex (by omega : 0 < k) ⟨k-1, by omega⟩ = ⟨0, by omega⟩ := by
      apply Fin.ext
      simp [nextIndex, show k-1+1 = k by omega]
    apply hb
    simpa only [he, segment] using c.touches_right ⟨k-1, by omega⟩

/-- Every indexed cycle of at most fuel+1 bits appears, provided the optional
guard retains its prefixes and the incidence lists include all actual edges. -/
theorem cycle_mem (c : IndexedTannerCycle I k) (hk : 3 ≤ k)
    (hc : ∀ v r, I v r → r ∈ checksAt v) (hb : ∀ v r, I v r → v ∈ bitsAt r)
    (guard : Trace V C → Bool) (hg : ∀ i hi, guard (segment c i hi) = true)
    (fuel : Nat) (hf : k-1 ≤ fuel) :
    segment c (k-1) (by omega) ∈ cycles checksAt bitsAt guard fuel (segment c 0 (by omega)) := by
  apply List.mem_filter.mpr
  exact ⟨(prefix_steps checksAt bitsAt c hc hb guard hg (k-1) (by omega)).mem_enumerate
    checksAt bitsAt fuel hf, prefix_closes checksAt bitsAt c hk hc hb⟩

end CycleEnumeration
end GrowthSearchIncidence
#print axioms GrowthSearchIncidence.CycleEnumeration.cycle_mem
