import LeanQEC.Stabilizer.GrowthSearchSparseInput

namespace GrowthSearchSparse
open GrowthSearchMask
variable {n r t : ℕ}

def branches (d : Tables n r t) (s : RuntimeState n r t) :
    List (Fin n) → List (RuntimeState n r t)
  | [] => []
  | q :: qs => extend d q s :: branches d (banRuntime q s) qs

/-- Cached branches have exactly the same supports, forbidden bits and order as
packed branches. This includes cumulative forbidding between siblings. -/
theorem branches_refines (d : Tables n r t) (s : RuntimeState n r t)
    (qs : List (Fin n)) :
    (branches d s qs).map (fun a => a.overlap.toPacked) =
      packedBranches s.overlap.toPacked qs := by
  induction qs generalizing s with
  | nil => rfl
  | cons q qs ih =>
    simp only [branches, List.map_cons, ih, extend, compactRuntime_eq]
    rfl

/-- Banning a sibling changes no cache used by RuntimeValid, even after an add. -/
lemma extend_ban_valid_iff (d : Tables n r t) (s : RuntimeState n r t) (q b : Fin n) :
    RuntimeValid d.rows d.stabs (extend d q (banRuntime b s)) ↔
      RuntimeValid d.rows d.stabs (extend d q s) := by
  simp only [extend, compactRuntime_eq]
  rfl

/-- Child validity needs only the validity of each addition at the parent.
Forbidden-bit updates do not change overlaps, sizes or syndromes. -/
theorem branches_valid (d : Tables n r t) (s : RuntimeState n r t)
    (qs : List (Fin n))
    (h : ∀ q ∈ qs, RuntimeValid d.rows d.stabs (extend d q s)) :
    ∀ a ∈ branches d s qs, RuntimeValid d.rows d.stabs a := by
  induction qs generalizing s with
  | nil => simp [branches]
  | cons q qs ih =>
    intro a ha
    rcases List.mem_cons.mp ha with he | ht
    · subst a
      exact h q (by simp)
    · apply ih (banRuntime q s) ?_ a ht
      intro b hb
      exact (extend_ban_valid_iff d s b q).mpr (h b (by simp [hb]))

theorem eligible_branches_valid (d : Tables n r t) (hd : d.Correct)
    (s : RuntimeState n r t) (hs : RuntimeValid d.rows d.stabs s)
    (qs : List (Fin n))
    (he : ∀ q ∈ qs, eligible d.weights d.stabIncident s.overlap q = true) :
    ∀ a ∈ branches d s qs, RuntimeValid d.rows d.stabs a :=
  branches_valid d s qs (fun q hq => extend_valid d hd q s hs (he q hq))

/-- Counted recursion over cached states. Callback correctness is a separate
obligation: this engine theorem alone does not certify any pruning policy. -/
def run (d : Tables n r t) (prune halt : RuntimeState n r t → Bool)
    (choices : RuntimeState n r t → List (Fin n)) :
    ℕ → RuntimeState n r t → Bool × ℕ
  | 0, s => (prune s, 1)
  | fuel + 1, s =>
    if prune s then (true, 1)
    else if halt s then (false, 1)
    else
      let result := allCount (run d prune halt choices fuel) (branches d s (choices s))
      (result.1, result.2 + 1)

theorem run_refines (d : Tables n r t) (hd : d.Correct)
    (prune halt : RuntimeState n r t → Bool)
    (choices : RuntimeState n r t → List (Fin n))
    (rp rh : PackedNode n → Bool) (rc : PackedNode n → List (Fin n))
    (hp : ∀ s, RuntimeValid d.rows d.stabs s → prune s = rp s.overlap.toPacked)
    (hh : ∀ s, RuntimeValid d.rows d.stabs s → halt s = rh s.overlap.toPacked)
    (hc : ∀ s, RuntimeValid d.rows d.stabs s → choices s = rc s.overlap.toPacked)
    (he : ∀ s, RuntimeValid d.rows d.stabs s → ∀ q ∈ choices s,
      eligible d.weights d.stabIncident s.overlap q = true)
    (fuel : ℕ) (s : RuntimeState n r t) (hs : RuntimeValid d.rows d.stabs s) :
    (run d prune halt choices fuel s).1 =
      (GrowthSearchMask.run rp rh rc fuel s.overlap.toPacked).1 := by
  induction fuel generalizing s with
  | zero => exact hp s hs
  | succ fuel ih =>
    simp only [run, GrowthSearchMask.run, hp s hs, hh s hs]
    split
    · rfl
    · split
      · rfl
      · simp only [allCount_fst]
        have hb := eligible_branches_valid d hd s hs (choices s) (he s hs)
        have ha : (branches d s (choices s)).all
            (fun a => (run d prune halt choices fuel a).1) =
            (branches d s (choices s)).all
            (fun a => (GrowthSearchMask.run rp rh rc fuel a.overlap.toPacked).1) := by
          apply Bool.eq_iff_iff.mpr
          simp only [List.all_eq_true]
          constructor <;> intro h a ham
          · rw [← ih a (hb a ham)]
            exact h a ham
          · rw [ih a (hb a ham)]
            exact h a ham
        rw [ha]
        have hm := congrArg
          (fun xs => xs.all (fun a => (GrowthSearchMask.run rp rh rc fuel a).1))
          (branches_refines d s (choices s))
        simpa only [List.all_map, Function.comp_def, hc s hs] using hm

end GrowthSearchSparse
#print axioms GrowthSearchSparse.branches_refines
#print axioms GrowthSearchSparse.eligible_branches_valid

#print axioms GrowthSearchSparse.run_refines
