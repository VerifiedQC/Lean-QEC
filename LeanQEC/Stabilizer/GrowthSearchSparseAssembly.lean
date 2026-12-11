import LeanQEC.Stabilizer.GrowthSearchSparseSplit

/-! Assemble root batches and split-root workers at a common original fuel.
Each split job keeps the remaining fuel computed by splitJobs. -/
namespace GrowthSearchSparse
variable {n r t : ℕ}

theorem sharedRoots_append (d : Tables n r t) (basis : List (Fin n × BitVec n))
    (distance fuel : ℕ) (xs ys : List (Root n r)) :
    sharedRoots d basis distance fuel (xs ++ ys) =
      (sharedRoots d basis distance fuel xs && sharedRoots d basis distance fuel ys) := by
  simp only [sharedRoots, List.all_append]
  cases d.check <;> simp

/-- An empty family of batches still needs the static table check. -/
theorem sharedRoots_flatten (d : Tables n r t) (basis : List (Fin n × BitVec n))
    (distance fuel : ℕ) (batches : List (List (Root n r)))
    (hd : d.check = true)
    (h : ∀ batch ∈ batches, sharedRoots d basis distance fuel batch = true) :
    sharedRoots d basis distance fuel batches.flatten = true := by
  induction batches with
  | nil => simp [sharedRoots, hd]
  | cons batch rest ih =>
    rw [List.flatten_cons, sharedRoots_append]
    simp only [h batch (by simp), ih (fun b hb => h b (by simp [hb])), Bool.and_self]

/-- Root validation is separate from worker acceptance and cannot be omitted.
Workers run the actual Lean frontier, with no externally copied states. -/
theorem sharedRoots_singleton_of_splitWorkers (d : Tables n r t)
    (basis : List (Fin n × BitVec n)) (distance fuel depth : ℕ) (root : Root n r)
    (hd : d.check = true)
    (hr : rootCheck d root.chosen root.forbidden root.syndrome = true)
    (workers : ℕ)
    (owner : Fin (splitJobs d basis (distance - 1) depth
      (fuel, rootState d root.chosen root.forbidden root.syndrome)).length → Fin workers)
    (caps : Fin workers → ℕ)
    (h : ∀ w, splitWorker d basis (distance - 1) depth
      (fuel, rootState d root.chosen root.forbidden root.syndrome)
      workers owner w (caps w) = true) :
    sharedRoots d basis distance fuel [root] = true := by
  have ha := splitWorkers_accepts d basis (distance - 1) depth
    (fuel, rootState d root.chosen root.forbidden root.syndrome) workers owner caps h
  simpa [sharedRoots, hd, hr] using ha

end GrowthSearchSparse
#print axioms GrowthSearchSparse.sharedRoots_append
#print axioms GrowthSearchSparse.sharedRoots_flatten
#print axioms GrowthSearchSparse.sharedRoots_singleton_of_splitWorkers
