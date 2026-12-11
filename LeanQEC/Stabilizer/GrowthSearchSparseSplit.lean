import LeanQEC.Stabilizer.GrowthSearchSparseLimit

namespace GrowthSearchSparse
open GrowthSearchMask
variable {n r t : ℕ}

/-- A subtask retains its remaining recursion fuel and the complete cached state,
including the cumulative forbidden bits assigned by `branches`. -/
abbrev SearchJob (n r t : ℕ) := ℕ × RuntimeState n r t

/-- Expand at most `depth` levels. Terminal nodes remain explicit jobs: in
particular a non-excluding halt must never disappear from the frontier. -/
def splitJobs (d : Tables n r t) (basis : List (Fin n × BitVec n)) (budget : ℕ) :
    ℕ → SearchJob n r t → List (SearchJob n r t)
  | 0, job => [job]
  | _depth + 1, (0, s) => [(0, s)]
  | depth + 1, (fuel + 1, s) =>
    let info := analyze d basis budget s
    if info.1 || info.2.1 then [(fuel + 1, s)]
    else (branches d s info.2.2).flatMap
      (fun child => splitJobs d basis budget depth (fuel, child))

/-- Splitting preserves exactly the exclusion Boolean, independent of runtime
validity assumptions. It does not equate counts from parallel executions. -/
theorem splitJobs_refines (d : Tables n r t) (basis : List (Fin n × BitVec n))
    (budget depth : ℕ) (job : SearchJob n r t) :
    (splitJobs d basis budget depth job).all
      (fun a => (runShared d basis budget a.1 a.2).1) =
    (runShared d basis budget job.1 job.2).1 := by
  induction depth generalizing job with
  | zero => simp [splitJobs]
  | succ depth ih =>
    rcases job with ⟨fuel, s⟩
    cases fuel with
    | zero => simp [splitJobs]
    | succ fuel =>
      simp only [splitJobs]
      split
      · simp
      · rename_i h
        have hp : (analyze d basis budget s).1 = false := by
          cases he : (analyze d basis budget s).1 <;> simp_all
        have hh : (analyze d basis budget s).2.1 = false := by
          cases he : (analyze d basis budget s).2.1 <;> simp_all
        simp only [List.all_flatMap, ih, runShared, hp, hh, Bool.false_eq_true,
          ↓reduceIte, allCount_fst]

/-- Each worker may have its own node allowance. Only a definite `true` result
from every generated job certifies the original root; `none` supplies no premise. -/
theorem splitJobs_accepts_of_limited (d : Tables n r t)
    (basis : List (Fin n × BitVec n)) (budget depth : ℕ) (job : SearchJob n r t)
    (h : ∀ a ∈ splitJobs d basis budget depth job, ∃ cap count,
      runLimited d basis budget a.1 cap a.2 = some (true, count)) :
    (runShared d basis budget job.1 job.2).1 = true := by
  rw [← splitJobs_refines d basis budget depth job, List.all_eq_true]
  intro a ha
  obtain ⟨cap, count, hc⟩ := h a ha
  exact congrArg Prod.fst (runLimited_refines d basis budget a.1 cap a.2 (true, count) hc)

/-- Worker statements refer to indices in the Lean-computed frontier, never to
an externally supplied copy of a state. Every valid index is required. -/
theorem splitJobs_accepts_of_indexed (d : Tables n r t)
    (basis : List (Fin n × BitVec n)) (budget depth : ℕ) (job : SearchJob n r t)
    (h : ∀ i : Fin (splitJobs d basis budget depth job).length, ∃ cap count,
      let a := (splitJobs d basis budget depth job)[i]
      runLimited d basis budget a.1 cap a.2 = some (true, count)) :
    (runShared d basis budget job.1 job.2).1 = true := by
  apply splitJobs_accepts_of_limited d basis budget depth job
  intro a ha
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp ha
  have hx := h ⟨i, hi⟩
  change ∃ cap count,
    runLimited d basis budget ((splitJobs d basis budget depth job)[i]).1 cap
      ((splitJobs d basis budget depth job)[i]).2 = some (true, count) at hx
  simpa only [he] using hx

/-- A total assignment of indices to workers permits any partitioning policy.
Each worker must certify all indices assigned to it; together they cannot omit
an index. Duplicate work is harmless. -/
theorem splitJobs_accepts_of_workers (d : Tables n r t)
    (basis : List (Fin n × BitVec n)) (budget depth : ℕ) (job : SearchJob n r t)
    (workers : ℕ)
    (owner : Fin (splitJobs d basis budget depth job).length → Fin workers)
    (h : ∀ w : Fin workers, ∀ i : Fin (splitJobs d basis budget depth job).length,
      owner i = w → ∃ cap count,
        let a := (splitJobs d basis budget depth job)[i]
        runLimited d basis budget a.1 cap a.2 = some (true, count)) :
    (runShared d basis budget job.1 job.2).1 = true :=
  splitJobs_accepts_of_indexed d basis budget depth job (fun i => h (owner i) i rfl)

end GrowthSearchSparse
#print axioms GrowthSearchSparse.splitJobs_refines
#print axioms GrowthSearchSparse.splitJobs_accepts_of_limited

#print axioms GrowthSearchSparse.splitJobs_accepts_of_indexed
#print axioms GrowthSearchSparse.splitJobs_accepts_of_workers
