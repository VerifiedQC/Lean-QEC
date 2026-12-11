import LeanQEC.Stabilizer.GrowthSearchSparseBranches

namespace GrowthSearchSparse
open GrowthSearchMask
variable {n r t : ℕ}

/-- Select the first unsatisfied row using the cached syndrome. -/
def choices (d : Tables n r t) (s : RuntimeState n r t) : List (Fin n) :=
  match (unsatisfiedCached s).head? with
  | none => []
  | some i => (d.rowBits i).filter (eligible d.weights d.stabIncident s.overlap)

lemma firstRow_cached (d : Tables n r t) (s : RuntimeState n r t)
    (hs : RuntimeValid d.rows d.stabs s) :
    (unsatisfiedCached s).head?.map d.rows =
      firstRow ((List.finRange r).map d.rows) s.overlap.toPacked := by
  rw [unsatisfiedCached_refines d.rows d.stabs s hs]
  simp [GrowthSearchPacked.unsatisfied, firstRow, List.find?_map, Function.comp_def]

lemma choices_eligible (d : Tables n r t) (s : RuntimeState n r t) :
    ∀ q ∈ choices d s, eligible d.weights d.stabIncident s.overlap q = true := by
  unfold choices
  split
  · simp
  · intro q hq
    exact (List.mem_filter.mp hq).2

theorem choices_refines (d : Tables n r t) (hd : d.Correct)
    (s : RuntimeState n r t) (hs : RuntimeValid d.rows d.stabs s) :
    choices d s = rowChoices ((List.finRange r).map d.rows)
      ((List.finRange t).map d.stabs) s.overlap.toPacked := by
  have he := eligible_refines d.stabs d.weights d.stabIncident hd.2.2.2.1 hd.2.2.1
    s.overlap hs.1
  unfold choices rowChoices
  rw [← firstRow_cached d s hs]
  cases hu : (unsatisfiedCached s).head? with
  | none => rfl
  | some i =>
    simp only [Option.map_some, hd.1 i, List.filter_filter]
    apply List.filter_congr
    intro q _
    rw [he q]
    have hb : GrowthSearchMask.eligible ((List.finRange t).map d.stabs)
        s.overlap.toPacked q = true →
        s.overlap.chosen.getLsbD q.val = false ∧
        s.overlap.forbidden.getLsbD q.val = false := by
      intro h
      rw [← he q] at h
      simp only [eligible, Bool.and_eq_true, decide_eq_true_eq] at h
      exact h.1
    cases hrow : (d.rows i).getLsbD q.val <;>
      cases hel : GrowthSearchMask.eligible ((List.finRange t).map d.stabs)
        s.overlap.toPacked q <;> simp_all [State.toPacked]

def prune (d : Tables n r t) (basis : List (Fin n × BitVec n))
    (budget : ℕ) (s : RuntimeState n r t) : Bool :=
  decide (budget < s.overlap.size ∨
    (budget - s.overlap.size) *
      maxCoverCached d.rowBits d.checkIncident d.weights d.stabIncident s <
      (unsatisfiedCached s).length) ||
    (decide (0 < s.overlap.size) && GrowthSearchPacked.reduce basis s.overlap.chosen)

theorem prune_refines (d : Tables n r t) (hd : d.Correct)
    (basis : List (Fin n × BitVec n)) (budget : ℕ)
    (s : RuntimeState n r t) (hs : RuntimeValid d.rows d.stabs s) :
    prune d basis budget s =
      (GrowthSearchPacked.prune d.rows ((List.finRange t).map d.stabs) budget s.overlap.toPacked ||
       GrowthSearchPacked.trivial basis s.overlap.toPacked) := by
  have hr : ∀ i q, q ∈ d.rowBits i ↔ (d.rows i).getLsbD q.val = true := by
    intro i q
    simp [hd.1 i]
  simp only [prune, GrowthSearchPacked.prune, GrowthSearchPacked.trivial,
    maxCoverCached_refines d.rows d.stabs d.rowBits d.checkIncident d.weights
      d.stabIncident hr hd.2.1 hd.2.2.2.1 hd.2.2.1 s hs,
    unsatisfiedCached_refines d.rows d.stabs s hs, hs.1.1, State.toPacked]
  rfl

def minimalSearch (d : Tables n r t) (basis : List (Fin n × BitVec n))
    (budget fuel : ℕ) (s : RuntimeState n r t) : Bool × ℕ :=
  run d (prune d basis budget) (fun s => (unsatisfiedCached s).head?.isNone)
    (choices d) fuel s

theorem minimalSearch_refines (d : Tables n r t) (hd : d.Correct)
    (basis : List (Fin n × BitVec n)) (budget fuel : ℕ)
    (s : RuntimeState n r t) (hs : RuntimeValid d.rows d.stabs s) :
    (minimalSearch d basis budget fuel s).1 =
      (GrowthSearchPacked.minimalSearch d.rows d.stabs basis budget fuel s.overlap.toPacked).1 := by
  unfold minimalSearch GrowthSearchPacked.minimalSearch
  apply run_refines d hd _ _ _ _ _ _ _ _ _ _ fuel s hs
  · exact prune_refines d hd basis budget
  · intro a ha
    rw [← firstRow_cached d a ha]
    cases (unsatisfiedCached a).head? <;> rfl
  · exact choices_refines d hd
  · intro a _
    exact choices_eligible d a

/-- Transfer to the original mathematical checker, not merely another executable. -/
theorem minimalSearch_certificate (d : Tables n r t) (hd : d.Correct)
    (basis : List (Fin n × BitVec n)) (budget fuel : ℕ)
    (s : RuntimeState n r t) (hs : RuntimeValid d.rows d.stabs s) :
    (minimalSearch d basis budget fuel s).1 =
      GrowthSearchCertificate.minimalExcludes (fun i => vector (d.rows i))
        (fun i => vector (d.stabs i)) (GrowthSearchPacked.reducerVectors basis)
        budget fuel s.overlap.toPacked.toNode := by
  rw [minimalSearch_refines d hd basis budget fuel s hs,
    GrowthSearchPacked.minimalSearch_refines]

/-- Invalid input is represented by none, never by successful exclusion. -/
def checkedSearch (d : Tables n r t) (basis : List (Fin n × BitVec n))
    (budget fuel : ℕ) (chosen forbidden : BitVec n) (syndrome : BitVec r) :
    Option (Bool × ℕ) :=
  (prepare d chosen forbidden syndrome).map (minimalSearch d basis budget fuel)

theorem checkedSearch_accepts (d : Tables n r t) (basis : List (Fin n × BitVec n))
    (budget fuel : ℕ) (chosen forbidden : BitVec n) (syndrome : BitVec r) (nodes : ℕ)
    (h : checkedSearch d basis budget fuel chosen forbidden syndrome = some (true, nodes)) :
    ∃ s, prepare d chosen forbidden syndrome = some s ∧
      GrowthSearchCertificate.minimalExcludes (fun i => vector (d.rows i))
        (fun i => vector (d.stabs i)) (GrowthSearchPacked.reducerVectors basis)
        budget fuel s.overlap.toPacked.toNode = true := by
  unfold checkedSearch at h
  cases hp : prepare d chosen forbidden syndrome with
  | none => simp [hp] at h
  | some s =>
    have hs := prepare_sound d chosen forbidden syndrome s hp
    have he : minimalSearch d basis budget fuel s = (true, nodes) := by
      simpa [hp] using h
    refine ⟨s, rfl, ?_⟩
    rw [← minimalSearch_certificate d hs.1 basis budget fuel s hs.2, he]

end GrowthSearchSparse
#print axioms GrowthSearchSparse.choices_refines
#print axioms GrowthSearchSparse.prune_refines
#print axioms GrowthSearchSparse.minimalSearch_refines

#print axioms GrowthSearchSparse.minimalSearch_certificate
#print axioms GrowthSearchSparse.checkedSearch_accepts
