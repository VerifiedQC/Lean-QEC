import LeanQEC.Stabilizer.GrowthSearchSparseSplit

/-! A conservative faster worker. The frontier, assignments and caps are unchanged.
A successful fast run certifies that the original worker accepts with the same
cap. Neither equality of counts nor any validity of the input tables is assumed. -/
namespace GrowthSearchSparse

open GrowthSearchMask
variable {n r t : ℕ}

private lemma splitHighBit (x : ℕ) (hx : x ≠ 0) (hp : x.log2 < r) :
    (List.finRange r).filter (fun i => x.testBit i.val) =
      (List.finRange r).filter (fun i => (x % 2 ^ x.log2).testBit i.val) ++
      [⟨x.log2, hp⟩] := by
  apply List.SortedLT.eq_of_mem_iff
  · exact ((List.sortedLT_finRange r).pairwise.filter _).sortedLT
  · rw [List.sortedLT_iff_pairwise, List.pairwise_append]
    refine ⟨(List.sortedLT_finRange r).pairwise.filter _, by simp, ?_⟩
    intro i hi j hj
    simp only [List.mem_singleton] at hj
    subst j
    simp [Nat.testBit_mod_two_pow] at hi
    exact hi.1
  · intro i
    simp only [List.mem_filter, List.mem_finRange, true_and, List.mem_append,
      List.mem_singleton, Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_eq,
      Fin.ext_iff]
    rcases lt_trichotomy i.val x.log2 with h|h|h
    · simp [h, ne_of_lt h]
    · simp [h, Nat.testBit_log2 hx]
    · have hb : x.testBit i.val = false := Nat.testBit_lt_two_pow ((Nat.log2_lt hx).mp h)
      simp [hb, ne_of_gt h]

lemma setBitsAux_eq (fuel x : ℕ) (h : x < 2 ^ fuel) (hf : fuel ≤ r) (acc : List (Fin r)) :
    setBitsAux r fuel x acc = (List.finRange r).filter (fun i => x.testBit i.val) ++ acc := by
  induction fuel generalizing x acc with
  | zero =>
    have hx : x = 0 := by simpa using h
    simp [setBitsAux, hx]
  | succ fuel ih =>
    by_cases hx : x = 0
    · simp [setBitsAux, hx]
    · have hp := (Nat.log2_lt hx).mpr h
      have hr : x.log2 < r := lt_of_lt_of_le hp hf
      have hm : x % 2 ^ x.log2 < 2 ^ fuel :=
        lt_of_lt_of_le (Nat.mod_lt _ (by positivity))
          (Nat.pow_le_pow_right (by decide) (by omega))
      rw [setBitsAux, if_neg hx, dif_pos hr, ih _ hm (by omega), splitHighBit x hx hr,
        List.append_assoc]
      rfl

theorem fastUnsatisfied_eq (s : RuntimeState n r t) :
    fastUnsatisfied s = unsatisfiedCached s := by
  rw [fastUnsatisfied, setBitsAux_eq _ _ s.syndrome.isLt le_rfl, List.append_nil]
  rfl

private lemma widthBound_le (d : Tables n r t) (q : Fin n) :
    (d.checkIncident q).length ≤ widthBound d := by
  have h := List.mem_finRange q
  unfold widthBound
  generalize List.finRange n = xs at *
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    rcases List.mem_cons.mp h with he | hm
    · subst a; exact le_max_left _ _
    · exact le_trans (ih hm) (le_max_right _ _)

private lemma max_lt_of_each {α : Type} (f : α → ℕ) (remaining need : ℕ)
    (hne : 0 < need) (xs : List α)
    (h : ∀ a ∈ xs, remaining * f a < need) :
    remaining * xs.foldr (fun a k => max (f a) k) 0 < need := by
  induction xs with
  | nil => simpa using hne
  | cons a xs ih =>
    rw [List.foldr_cons, max_def]
    split
    · exact ih (fun b hb => h b (by simp [hb]))
    · exact h a (by simp)

lemma canCover_false (d : Tables n r t) (s : RuntimeState n r t)
    (remaining : ℕ) (u : List (Fin r)) (hne : 0 < u.length)
    (h : canCover d s (widthBound d) remaining u = false) :
    remaining * ((u.flatMap d.rowBits).filter (eligible d.weights d.stabIncident s.overlap)).foldr
      (fun q k => max (coverageCached d.checkIncident s q) k) 0 < u.length := by
  apply max_lt_of_each _ _ _ hne
  intro q hq
  obtain ⟨hm, he⟩ := List.mem_filter.mp hq
  obtain ⟨i, hi, hqi⟩ := List.mem_flatMap.mp hm
  by_contra! hc
  have hw : coverageCached d.checkIncident s q ≤ widthBound d :=
    (List.length_filter_le _ _).trans (widthBound_le d q)
  have hx : canCover d s (widthBound d) remaining u = true := by
    simp only [canCover, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true]
    exact ⟨hc.trans (Nat.mul_le_mul_left _ hw), i, hi, q, hqi, hc, he⟩
  simp [h] at hx

theorem fastPrune_sound (d : Tables n r t) (basis : List (Fin n × BitVec n))
    (budget : ℕ) (s : RuntimeState n r t)
    (h : fastPrune d basis budget (widthBound d) s (fastUnsatisfied s) = true) :
    (analyze d basis budget s).1 = true := by
  rw [fastUnsatisfied_eq, fastPrune] at h
  rw [analyze_eq]
  unfold prune
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h ⊢
  rcases h with hs | hu
  · exact .inl (.inl hs)
  · split at hu
    · exact .inr hu
    · rename_i hne
      have hp : 0 < (unsatisfiedCached s).length := by simpa [List.length_pos_iff] using hne
      exact .inl (.inr (canCover_false d s _ _ hp (by simpa using hu)))

private lemma fastAll_sound {α : Type} (f : ℕ → α → Option ℕ)
    (g : α → Bool × ℕ)
    (hf : ∀ cap a left, f cap a = some left → (g a).1 = true ∧ (g a).2 + left ≤ cap)
    (cap : ℕ) (xs : List α) (left : ℕ) (h : fastAll f cap xs = some left) :
    (allCount g xs).1 = true ∧ (allCount g xs).2 + left ≤ cap := by
  induction xs generalizing cap with
  | nil => simp [fastAll] at h; simp [allCount, h]
  | cons a xs ih =>
    cases he : f cap a with
    | none => simp [fastAll, he] at h
    | some k =>
      obtain ⟨ha, hb⟩ := hf cap a k he
      obtain ⟨hc, hd⟩ := ih k (by simpa [fastAll, he] using h)
      simp only [allCount, ha, ↓reduceIte, hc, true_and]
      omega

theorem lazyBranches_eq (d : Tables n r t) (s : RuntimeState n r t) (qs : List (Fin n)) :
    lazyBranches d s qs = branches d s qs := by
  induction qs generalizing s with
  | nil => rfl
  | cons q qs ih => simp only [lazyBranches, branches, extend, compactRuntime_eq, ih]

theorem fastRun_sound (d : Tables n r t) (basis : List (Fin n × BitVec n))
    (budget fuel cap : ℕ) (s : RuntimeState n r t) (left : ℕ)
    (h : fastRun d basis budget (widthBound d) fuel cap s = some left) :
    (runShared d basis budget fuel s).1 = true ∧
    (runShared d basis budget fuel s).2 + left ≤ cap := by
  induction fuel generalizing cap s left with
  | zero =>
    cases cap with
    | zero => simp [fastRun] at h
    | succ cap =>
      simp only [fastRun] at h
      split at h
      · rename_i hp
        have he := fastPrune_sound d basis budget s hp
        simp only [Option.some.injEq] at h
        simp [runShared, he, h, Nat.add_comm]
      · contradiction
  | succ fuel ih =>
    cases cap with
    | zero => simp [fastRun] at h
    | succ cap =>
      simp only [fastRun] at h
      split at h
      · rename_i hp
        have he := fastPrune_sound d basis budget s hp
        simp only [Option.some.injEq] at h
        simp [runShared, he, h, Nat.add_comm]
      · split at h
        · contradiction
        · rename_i hh
          have he : (fastUnsatisfied s).head?.isNone = (analyze d basis budget s).2.1 := by
            rw [fastUnsatisfied_eq]; rfl
          have hc : fastChoices d s (fastUnsatisfied s) = (analyze d basis budget s).2.2 := by
            rw [fastUnsatisfied_eq]; rfl
          rw [he] at hh
          rw [hc, lazyBranches_eq] at h
          obtain ⟨ha, hb⟩ := fastAll_sound _ _ ih _ _ _ h
          simp only [runShared, hh, Bool.false_eq_true, ↓reduceIte]
          split
          · exact ⟨rfl, by omega⟩
          · exact ⟨ha, by omega⟩

theorem fastSplitWorker_sound (d : Tables n r t) (basis : List (Fin n × BitVec n))
    (budget depth : ℕ) (job : SearchJob n r t) (workers : ℕ)
    (owner : Fin (splitJobs d basis budget depth job).length → Fin workers)
    (w : Fin workers) (cap : ℕ)
    (h : fastSplitWorker d basis budget depth job workers owner w cap = true) :
    splitWorker d basis budget depth job workers owner w cap = true := by
  unfold fastSplitWorker at h
  unfold splitWorker
  apply List.all_eq_true.mpr
  intro i hi
  have hx := List.all_eq_true.mp h i hi
  by_cases he : owner i = w
  · simp only [he, ↓reduceIte] at hx ⊢
    obtain ⟨left, hl⟩ := Option.isSome_iff_exists.mp hx
    obtain ⟨ha, hb⟩ := fastRun_sound _ _ _ _ _ _ _ hl
    have hr := runLimited_sufficient _ _ _ _ _ _ (le_trans (Nat.le_add_right _ _) hb)
    rw [hr]
    rw [show runShared d basis budget (splitJobs d basis budget depth job)[i].1
      (splitJobs d basis budget depth job)[i].2 = (true, _) from Prod.ext ha rfl]
  · simp [he]

end GrowthSearchSparse

#print axioms GrowthSearchSparse.fastSplitWorker_sound
