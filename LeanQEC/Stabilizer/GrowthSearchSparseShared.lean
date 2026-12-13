import LeanQEC.Stabilizer.GrowthSearchSparseRoots

namespace GrowthSearchSparse
open GrowthSearchMask
variable {n r t : ℕ}

lemma analyze_eq (d : Tables n r t) (basis : List (Fin n × BitVec n))
    (budget : ℕ) (s : RuntimeState n r t) :
    analyze d basis budget s =
      (prune d basis budget s, (unsatisfiedCached s).head?.isNone, choices d s) := rfl

def runShared (d : Tables n r t) (basis : List (Fin n × BitVec n))
    (budget : ℕ) : ℕ → RuntimeState n r t → Bool × ℕ
  | 0, s => ((analyze d basis budget s).1, 1)
  | fuel + 1, s =>
    let info := analyze d basis budget s
    if info.1 then (true, 1)
    else if info.2.1 then (false, 1)
    else
      let result := allCount (runShared d basis budget fuel) (branches d s info.2.2)
      (result.1, result.2 + 1)

/-- Both exclusion results and instrumentation counts are unchanged by sharing. -/
theorem runShared_eq (d : Tables n r t) (basis : List (Fin n × BitVec n))
    (budget fuel : ℕ) (s : RuntimeState n r t) :
    runShared d basis budget fuel s = minimalSearch d basis budget fuel s := by
  induction fuel generalizing s with
  | zero => rfl
  | succ fuel ih =>
    have hf : runShared d basis budget fuel = minimalSearch d basis budget fuel := funext ih
    simp only [runShared, analyze_eq, hf, minimalSearch, run]
    rfl

/-- Validate static tables once, then use the shared execution path for each root. -/
def sharedRoots (d : Tables n r t) (basis : List (Fin n × BitVec n))
    (distance fuel : ℕ) (roots : List (Root n r)) : Bool :=
  d.check && roots.all (fun a =>
    rootCheck d a.chosen a.forbidden a.syndrome &&
    (runShared d basis (distance - 1) fuel
      (rootState d a.chosen a.forbidden a.syndrome)).1)

theorem sharedRoots_eq (d : Tables n r t) (basis : List (Fin n × BitVec n))
    (distance fuel : ℕ) (roots : List (Root n r)) :
    sharedRoots d basis distance fuel roots = checkedRoots d basis distance fuel roots := by
  simp only [sharedRoots, checkedRoots, runShared_eq]

theorem sharedRoots_certificate (d : Tables n r t) (basis : List (Fin n × BitVec n))
    (distance fuel : ℕ) (roots : List (Root n r))
    (h : sharedRoots d basis distance fuel roots = true) :
    GrowthSearchCertificate.rootsCertificate (fun i => vector (d.rows i))
      (fun i => vector (d.stabs i)) (GrowthSearchPacked.reducerVectors basis)
      distance fuel (roots.map Root.toNode) = true := by
  apply checkedRoots_certificate d basis distance fuel roots
  rwa [sharedRoots_eq] at h

end GrowthSearchSparse
#print axioms GrowthSearchSparse.runShared_eq
#print axioms GrowthSearchSparse.sharedRoots_certificate
