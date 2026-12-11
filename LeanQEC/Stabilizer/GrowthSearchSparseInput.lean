import LeanQEC.Stabilizer.GrowthSearchSparse

/-! Checked static tables and root caches for the sparse executor. Rejection is
inconclusive: only accepted inputs carry the invariants used by the search. -/
namespace GrowthSearchSparse
open GrowthSearchMask

structure Tables (n r t : ℕ) where
  rows : Fin r → BitVec n
  stabs : Fin t → BitVec n
  columns : Fin n → BitVec r
  rowBits : Fin r → List (Fin n)
  checkIncident : Fin n → List (Fin r)
  stabIncident : Fin n → List (Fin t)
  weights : Fin t → ℕ

def Tables.Correct {n r t : ℕ} (d : Tables n r t) : Prop :=
  (∀ i, d.rowBits i = (List.finRange n).filter (fun q => (d.rows i).getLsbD q.val)) ∧
  (∀ q, d.checkIncident q = (List.finRange r).filter (fun i => (d.rows i).getLsbD q.val)) ∧
  (∀ q i, i ∈ d.stabIncident q ↔ (d.stabs i).getLsbD q.val = true) ∧
  (∀ i, d.weights i = count (d.stabs i)) ∧
  (∀ q i, (d.columns q).getLsbD i.val = (d.rows i).getLsbD q.val)

instance {n r t : ℕ} (d : Tables n r t) : Decidable d.Correct := by
  unfold Tables.Correct
  infer_instance

def Tables.check {n r t : ℕ} (d : Tables n r t) : Bool := decide d.Correct

theorem Tables.check_sound {n r t : ℕ} (d : Tables n r t)
    (h : d.check = true) : d.Correct := of_decide_eq_true h

/-- Materialize counters once, rather than retaining a chain of update closures.
The resulting function closes over one array, whose entries are natural counts. -/
def materialize {n t : ℕ} (s : State n t) : State n t :=
  let counters := Array.ofFn s.overlaps
  { s with overlaps := fun i => counters[i.val]'(by simpa only [counters, Array.size_ofFn] using i.isLt) }

theorem materialize_eq {n t : ℕ} (s : State n t) : materialize s = s := by
  simp [materialize]

/-- The supplied syndrome is checked, never trusted. Counts are recomputed from
chosen bits once at a root and materialized before recursive extension. -/
def rootState {n r t : ℕ} (d : Tables n r t)
    (chosen forbidden : BitVec n) (syndrome : BitVec r) : RuntimeState n r t :=
  ⟨materialize ⟨chosen, forbidden, count chosen, fun i => count (chosen &&& d.stabs i)⟩,
   syndrome⟩

def rootCheck {n r t : ℕ} (d : Tables n r t)
    (chosen _forbidden : BitVec n) (syndrome : BitVec r) : Bool :=
  decide ((∀ i, 2 * count (chosen &&& d.stabs i) ≤ count (d.stabs i)) ∧
    ∀ i, syndrome.getLsbD i.val = oddOverlap (d.rows i) chosen)

theorem rootCheck_sound {n r t : ℕ} (d : Tables n r t)
    (chosen forbidden : BitVec n) (syndrome : BitVec r)
    (h : rootCheck d chosen forbidden syndrome = true) :
    RuntimeValid d.rows d.stabs (rootState d chosen forbidden syndrome) := by
  obtain ⟨hb, hs⟩ := of_decide_eq_true h
  simp only [rootState, materialize_eq, RuntimeValid, Valid]
  exact ⟨⟨True.intro, fun _ => True.intro, hb⟩, hs⟩

/-- Array materialization preserves all runtime invariants after an extension. -/
def compactRuntime {n r t : ℕ} (s : RuntimeState n r t) : RuntimeState n r t :=
  { s with overlap := materialize s.overlap }

theorem compactRuntime_eq {n r t : ℕ} (s : RuntimeState n r t) : compactRuntime s = s := by
  simp [compactRuntime, materialize_eq]

/-- Invalid static tables or root caches return no runnable state. In particular,
rejection is not a certificate of exclusion. -/
def prepare {n r t : ℕ} (d : Tables n r t)
    (chosen forbidden : BitVec n) (syndrome : BitVec r) : Option (RuntimeState n r t) :=
  if d.check && rootCheck d chosen forbidden syndrome then
    some (rootState d chosen forbidden syndrome)
  else none

theorem prepare_sound {n r t : ℕ} (d : Tables n r t)
    (chosen forbidden : BitVec n) (syndrome : BitVec r) (s : RuntimeState n r t)
    (h : prepare d chosen forbidden syndrome = some s) :
    d.Correct ∧ RuntimeValid d.rows d.stabs s := by
  unfold prepare at h
  split at h
  next hc =>
    have he : d.check = true ∧ rootCheck d chosen forbidden syndrome = true := by
      simpa only [Bool.and_eq_true] using hc
    cases Option.some.inj h
    exact ⟨d.check_sound he.1, rootCheck_sound d chosen forbidden syndrome he.2⟩
  next => contradiction

/-- A checked extension materializes all overlap counters, so subsequent reads
index a flat array instead of traversing the history of recursive closures. -/
def extend {n r t : ℕ} (d : Tables n r t) (q : Fin n)
    (s : RuntimeState n r t) : RuntimeState n r t :=
  compactRuntime (addRuntime d.stabs d.columns q s)

theorem extend_valid {n r t : ℕ} (d : Tables n r t) (hd : d.Correct)
    (q : Fin n) (s : RuntimeState n r t) (hs : RuntimeValid d.rows d.stabs s)
    (he : eligible d.weights d.stabIncident s.overlap q = true) :
    RuntimeValid d.rows d.stabs (extend d q s) := by
  rw [extend, compactRuntime_eq]
  exact addRuntime_valid d.rows d.stabs d.columns hd.2.2.2.2 d.weights
    d.stabIncident hd.2.2.2.1 hd.2.2.1 s hs q he

end GrowthSearchSparse
#print axioms GrowthSearchSparse.Tables.check_sound
#print axioms GrowthSearchSparse.rootCheck_sound
#print axioms GrowthSearchSparse.materialize_eq

#print axioms GrowthSearchSparse.prepare_sound
#print axioms GrowthSearchSparse.extend_valid
