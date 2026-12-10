import LeanQEC.Stabilizer.GrowthSearchSparseShared

namespace GrowthSearchSparse
open GrowthSearchMask
variable {n r t : ℕ}

/-- A shared node allowance. `none` means the allowance was exhausted, never
an exclusion result. Empty branch lists consume no additional node. -/
def allCountLimit {α : Type} (f : Nat → α → Option (Bool × Nat)) :
    Nat → List α → Option (Bool × Nat)
  | _, [] => some (true, 0)
  | cap, a :: rest => do
    let result ← f cap a
    if !result.1 then return (false, result.2)
    let tail ← allCountLimit f (cap - result.2) rest
    return (tail.1, result.2 + tail.2)

/-- The allowance is global across siblings, unlike the recursion-depth fuel. -/
def runLimited (d : Tables n r t) (basis : List (Fin n × BitVec n))
    (budget : Nat) : Nat → Nat → RuntimeState n r t → Option (Bool × Nat)
  | _, 0, _ => none
  | 0, _cap + 1, s => some ((analyze d basis budget s).1, 1)
  | fuel + 1, cap + 1, s =>
    let info := analyze d basis budget s
    if info.1 then some (true, 1)
    else if info.2.1 then some (false, 1)
    else do
      let result ← allCountLimit (runLimited d basis budget fuel) cap
        (branches d s info.2.2)
      return (result.1, result.2 + 1)

lemma allCountLimit_refines {α : Type} (f : Nat → α → Option (Bool × Nat))
    (g : α → Bool × Nat)
    (hf : ∀ cap a result, f cap a = some result → g a = result)
    (cap : Nat) (xs : List α) (result : Bool × Nat)
    (h : allCountLimit f cap xs = some result) : allCount g xs = result := by
  induction xs generalizing cap result with
  | nil => simpa [allCountLimit, allCount] using h
  | cons a xs ih =>
    simp only [allCountLimit] at h
    cases he : f cap a with
    | none => simp [he] at h
    | some v =>
      have hg := hf cap a v he
      cases hv : v.1 <;> simp [he, hv] at h
      · subst result
        simp [allCount, hg, hv]
      · cases ht : allCountLimit f (cap - v.2) xs with
        | none => simp [ht] at h
        | some w =>
          simp [ht] at h
          subst result
          simp [allCount, hg, hv, ih _ _ ht]

lemma allCountLimit_bound {α : Type} (f : Nat → α → Option (Bool × Nat))
    (hf : ∀ cap a result, f cap a = some result → result.2 ≤ cap)
    (cap : Nat) (xs : List α) (result : Bool × Nat)
    (h : allCountLimit f cap xs = some result) : result.2 ≤ cap := by
  induction xs generalizing cap result with
  | nil =>
    simp only [allCountLimit, Option.some.injEq] at h
    subst result
    exact Nat.zero_le cap
  | cons a xs ih =>
    simp only [allCountLimit] at h
    cases he : f cap a with
    | none => simp [he] at h
    | some v =>
      have hb := hf cap a v he
      cases hv : v.1 <;> simp [he, hv] at h
      · subst result
        exact hb
      · cases ht : allCountLimit f (cap - v.2) xs with
        | none => simp [ht] at h
        | some w =>
          simp [ht] at h
          subst result
          have hw := ih _ _ ht
          dsimp at *
          omega

theorem runLimited_bound (d : Tables n r t) (basis : List (Fin n × BitVec n))
    (budget fuel cap : Nat) (s : RuntimeState n r t) (result : Bool × Nat)
    (h : runLimited d basis budget fuel cap s = some result) : result.2 ≤ cap := by
  induction fuel generalizing cap s result with
  | zero =>
    cases cap with
    | zero => simp [runLimited] at h
    | succ cap =>
      simp only [runLimited, Option.some.injEq] at h
      subst result
      simp
  | succ fuel ih =>
    cases cap with
    | zero => simp [runLimited] at h
    | succ cap =>
      simp only [runLimited] at h
      split at h
      · simp only [Option.some.injEq] at h
        subst result
        simp
      · split at h
        · simp only [Option.some.injEq] at h
          subst result
          simp
        · cases ht : allCountLimit (runLimited d basis budget fuel) cap
              (branches d s (analyze d basis budget s).2.2) with
          | none => simp [ht] at h
          | some v =>
            simp [ht] at h
            subst result
            have hb := allCountLimit_bound _
              (fun cap s result h => ih cap s result h) _ _ _ ht
            dsimp
            omega

/-- A completed bounded run has exactly the same Boolean and node count as the
verified shared engine. In particular a capped run cannot manufacture success. -/
theorem runLimited_refines (d : Tables n r t) (basis : List (Fin n × BitVec n))
    (budget fuel cap : Nat) (s : RuntimeState n r t) (result : Bool × Nat)
    (h : runLimited d basis budget fuel cap s = some result) :
    runShared d basis budget fuel s = result := by
  induction fuel generalizing cap s result with
  | zero =>
    cases cap with
    | zero => simp [runLimited] at h
    | succ cap => simpa [runLimited, runShared] using h
  | succ fuel ih =>
    cases cap with
    | zero => simp [runLimited] at h
    | succ cap =>
      simp only [runLimited] at h
      split at h
      · simp_all [runShared]
      · split at h
        · simp_all [runShared]
        · rename_i hp hh
          cases ht : allCountLimit (runLimited d basis budget fuel) cap
              (branches d s (analyze d basis budget s).2.2) with
          | none => simp [ht] at h
          | some v =>
            simp [ht] at h
            subst result
            have he := allCountLimit_refines _ _
              (fun cap s result h => ih cap s result h) _ _ _ ht
            simp [runShared, hp, hh, he]

lemma allCountLimit_sufficient {α : Type} (f : Nat → α → Option (Bool × Nat))
    (g : α → Bool × Nat)
    (hf : ∀ cap a, (g a).2 ≤ cap → f cap a = some (g a))
    (cap : Nat) (xs : List α) (h : (allCount g xs).2 ≤ cap) :
    allCountLimit f cap xs = some (allCount g xs) := by
  induction xs generalizing cap with
  | nil => rfl
  | cons a xs ih =>
    cases hg : (g a).1
    · have hb : (g a).2 ≤ cap := by simpa [allCount, hg] using h
      simp [allCountLimit, hf cap a hb, allCount, hg]
    · have hb : (g a).2 + (allCount g xs).2 ≤ cap := by
        simpa [allCount, hg] using h
      have ha : (g a).2 ≤ cap := by omega
      have ht : (allCount g xs).2 ≤ cap - (g a).2 := by omega
      simp [allCountLimit, hf cap a ha, allCount, hg, ih _ ht]

theorem runLimited_sufficient (d : Tables n r t) (basis : List (Fin n × BitVec n))
    (budget fuel cap : Nat) (s : RuntimeState n r t)
    (h : (runShared d basis budget fuel s).2 ≤ cap) :
    runLimited d basis budget fuel cap s = some (runShared d basis budget fuel s) := by
  induction fuel generalizing cap s with
  | zero =>
    cases cap with
    | zero => simp [runShared] at h
    | succ cap => rfl
  | succ fuel ih =>
    have positive : 0 < (runShared d basis budget (fuel+1) s).2 := by
      simp only [runShared]
      split
      · omega
      · split <;> simp
    cases cap with
    | zero => omega
    | succ cap =>
      simp only [runShared] at h ⊢
      simp only [runLimited]
      split
      · rfl
      · split
        · rfl
        · rename_i hp hh
          have hb : (allCount (runShared d basis budget fuel)
              (branches d s (analyze d basis budget s).2.2)).2 ≤ cap := by
            simpa [hp, hh] using h
          have ht := allCountLimit_sufficient _ _ (fun cap s h => ih cap s h) _ _ hb
          simp [ht]

/-- Exhaustion means the uncapped execution requires strictly more nodes. -/
theorem runLimited_none_iff (d : Tables n r t) (basis : List (Fin n × BitVec n))
    (budget fuel cap : Nat) (s : RuntimeState n r t) :
    runLimited d basis budget fuel cap s = none ↔
      cap < (runShared d basis budget fuel s).2 := by
  constructor
  · intro h
    by_contra hn
    have hs := runLimited_sufficient d basis budget fuel cap s (by omega)
    simp [h] at hs
  · intro h
    cases he : runLimited d basis budget fuel cap s with
    | none => rfl
    | some result =>
      have hb := runLimited_bound d basis budget fuel cap s result he
      have hr := runLimited_refines d basis budget fuel cap s result he
      rw [hr] at h
      omega

end GrowthSearchSparse
#print axioms GrowthSearchSparse.runLimited_refines
#print axioms GrowthSearchSparse.runLimited_bound

#print axioms GrowthSearchSparse.runLimited_sufficient

#print axioms GrowthSearchSparse.runLimited_none_iff
