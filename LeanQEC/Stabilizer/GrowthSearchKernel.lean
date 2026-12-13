import Init

/-! Executable definitions shared by the small search leaves and their
correctness proofs. Keep this file independent of Mathlib and of the
quantum code model so that leaf elaboration fits in limited memory. -/

namespace GrowthSearchMask
variable {n : Nat}

/-- A single bit, indexed in the finite coordinate type. -/
def singleton (q : Fin n) : BitVec n := BitVec.ofNat n (2 ^ q.val)

def addBit (q : Fin n) (bits : BitVec n) : BitVec n := bits ||| singleton q

/-- Natural-valued count avoids the modular result type of BitVec.cpop. -/
def count (bits : BitVec n) : Nat := bits.cpopNatRec n 0

end GrowthSearchMask

namespace GrowthSearchPacked
variable {n : Nat}

def reduce : List (Fin n × BitVec n) → BitVec n → Bool
  | [], bits => decide (bits = 0)
  | (pivot, row) :: rest, bits =>
    reduce rest (if bits.getLsbD pivot.val then bits ^^^ row else bits)

end GrowthSearchPacked

namespace GrowthSearchSparse
open GrowthSearchMask
variable {n t : Nat}

structure State (n t : Nat) where
  chosen : BitVec n
  forbidden : BitVec n
  size : Nat
  overlaps : Fin t → Nat

def eligible (weights : Fin t → Nat) (incident : Fin n → List (Fin t))
    (s : State n t) (q : Fin n) : Bool :=
  decide (s.chosen.getLsbD q.val = false ∧ s.forbidden.getLsbD q.val = false) &&
    (incident q).all (fun i => decide (2 * (s.overlaps i + 1) ≤ weights i))

/-- Counts are updated without scanning a mask; evaluating one overlap counter
uses the corresponding stabilizer's single incidence bit. -/
def add (stabs : Fin t → BitVec n) (q : Fin n) (s : State n t) : State n t :=
  ⟨addBit q s.chosen, s.forbidden, s.size + 1,
   fun i => s.overlaps i + if (stabs i).getLsbD q.val then 1 else 0⟩

def ban (q : Fin n) (s : State n t) : State n t :=
  { s with forbidden := addBit q s.forbidden }

/-- Runtime syndrome cache, separated from the overlap state to keep both
invariants and their static data dependencies explicit. -/
structure RuntimeState (n r t : Nat) where
  overlap : State n t
  syndrome : BitVec r

def addRuntime {r : Nat} (stabs : Fin t → BitVec n) (columns : Fin n → BitVec r)
    (q : Fin n) (s : RuntimeState n r t) : RuntimeState n r t :=
  ⟨add stabs q s.overlap, s.syndrome ^^^ columns q⟩

def banRuntime {r : Nat} (q : Fin n) (s : RuntimeState n r t) : RuntimeState n r t :=
  { s with overlap := ban q s.overlap }

def unsatisfiedCached {r : Nat} (s : RuntimeState n r t) : List (Fin r) :=
  (List.finRange r).filter (fun i => s.syndrome.getLsbD i.val)

def coverageCached {r : Nat} (checkIncident : Fin n → List (Fin r))
    (s : RuntimeState n r t) (q : Fin n) : Nat :=
  ((checkIncident q).filter (fun i => s.syndrome.getLsbD i.val)).length

end GrowthSearchSparse

namespace GrowthSearchSparse
open GrowthSearchMask

structure Tables (n r t : Nat) where
  rows : Fin r → BitVec n
  stabs : Fin t → BitVec n
  columns : Fin n → BitVec r
  rowBits : Fin r → List (Fin n)
  checkIncident : Fin n → List (Fin r)
  stabIncident : Fin n → List (Fin t)
  weights : Fin t → Nat

/-- Materialize counters once, rather than retaining a chain of update closures.
The resulting function closes over one array, whose entries are natural counts. -/
def materialize {n t : Nat} (s : State n t) : State n t :=
  let counters := Array.ofFn s.overlaps
  { s with overlaps := fun i => counters[i.val]'(by simpa only [counters, Array.size_ofFn] using i.isLt) }

/-- The supplied syndrome is checked, never trusted. Counts are recomputed from
chosen bits once at a root and materialized before recursive extension. -/
def rootState {n r t : Nat} (d : Tables n r t)
    (chosen forbidden : BitVec n) (syndrome : BitVec r) : RuntimeState n r t :=
  ⟨materialize ⟨chosen, forbidden, count chosen, fun i => count (chosen &&& d.stabs i)⟩,
   syndrome⟩

/-- Array materialization preserves all runtime invariants after an extension. -/
def compactRuntime {n r t : Nat} (s : RuntimeState n r t) : RuntimeState n r t :=
  { s with overlap := materialize s.overlap }

/-- A checked extension materializes all overlap counters, so subsequent reads
index a flat array instead of traversing the history of recursive closures. -/
def extend {n r t : Nat} (d : Tables n r t) (q : Fin n)
    (s : RuntimeState n r t) : RuntimeState n r t :=
  compactRuntime (addRuntime d.stabs d.columns q s)

end GrowthSearchSparse

namespace GrowthSearchSparse
open GrowthSearchMask
variable {n r t : Nat}

def branches (d : Tables n r t) (s : RuntimeState n r t) :
    List (Fin n) → List (RuntimeState n r t)
  | [] => []
  | q :: qs => extend d q s :: branches d (banRuntime q s) qs

end GrowthSearchSparse

namespace GrowthSearchSparse
open GrowthSearchMask
variable {n r t : Nat}

structure Root (n r : Nat) where
  chosen : BitVec n
  forbidden : BitVec n
  syndrome : BitVec r

end GrowthSearchSparse

namespace GrowthSearchSparse
open GrowthSearchMask
variable {n r t : Nat}

/-- One cached unsatisfied-row list per visited node, used by all three policies. -/
def analyze (d : Tables n r t) (basis : List (Fin n × BitVec n))
    (budget : Nat) (s : RuntimeState n r t) : Bool × Bool × List (Fin n) :=
  let u := unsatisfiedCached s
  let candidates := u.flatMap d.rowBits
  let cover := (candidates.filter (eligible d.weights d.stabIncident s.overlap)).foldr
    (fun q k => max (coverageCached d.checkIncident s q) k) 0
  let pruned := decide (budget < s.overlap.size ∨
      (budget - s.overlap.size) * cover < u.length) ||
    (decide (0 < s.overlap.size) && GrowthSearchPacked.reduce basis s.overlap.chosen)
  let next := match u.head? with
    | none => []
    | some i => (d.rowBits i).filter (eligible d.weights d.stabIncident s.overlap)
  (pruned, u.head?.isNone, next)

end GrowthSearchSparse

namespace GrowthSearchSparse
open GrowthSearchMask
variable {n r t : Nat}

/-- A subtask retains its remaining recursion fuel and the complete cached state,
including the cumulative forbidden bits assigned by `branches`. -/
abbrev SearchJob (n r t : Nat) := Nat × RuntimeState n r t

/-- Expand at most `depth` levels. Terminal nodes remain explicit jobs: in
particular a non-excluding halt must never disappear from the frontier. -/
def splitJobs (d : Tables n r t) (basis : List (Fin n × BitVec n)) (budget : Nat) :
    Nat → SearchJob n r t → List (SearchJob n r t)
  | 0, job => [job]
  | _depth + 1, (0, s) => [(0, s)]
  | depth + 1, (fuel + 1, s) =>
    let info := analyze d basis budget s
    if info.1 || info.2.1 then [(fuel + 1, s)]
    else (branches d s info.2.2).flatMap
      (fun child => splitJobs d basis budget depth (fuel, child))

end GrowthSearchSparse

namespace GrowthSearchSparse
open GrowthSearchMask
variable {n r t : Nat}

/-- Enumerate set bits from the top, accumulating them in increasing order. -/
def setBitsAux (r : Nat) : Nat → Nat → List (Fin r) → List (Fin r)
  | 0, _, acc => acc
  | fuel + 1, x, acc =>
    if x = 0 then acc
    else if h : x.log2 < r then
      setBitsAux r fuel (x % 2 ^ x.log2) (⟨x.log2, h⟩ :: acc)
    else acc

def fastUnsatisfied (s : RuntimeState n r t) : List (Fin r) :=
  setBitsAux r r s.syndrome.toNat []

/-- This inexpensive bound is computed once for the worker, not per node. -/
def widthBound (d : Tables n r t) : Nat :=
  (List.finRange n).foldr (fun q k => max (d.checkIncident q).length k) 0

/-- Stop as soon as one eligible bit reaches the necessary coverage.
The global bound can also rule out all candidates before inspecting any of them. -/
def canCover (d : Tables n r t) (s : RuntimeState n r t)
    (width remaining : Nat) (u : List (Fin r)) : Bool :=
  let need := u.length
  decide (need ≤ remaining * width) &&
    u.any (fun i => (d.rowBits i).any fun q =>
      decide (need ≤ remaining * coverageCached d.checkIncident s q) &&
        eligible d.weights d.stabIncident s.overlap q)

/-- Dropping the reducer test for nonempty syndrome can only remove a prune.
In particular, no assumption about the supplied basis is needed here. -/
def fastPrune (d : Tables n r t) (basis : List (Fin n × BitVec n))
    (budget width : Nat) (s : RuntimeState n r t) (u : List (Fin r)) : Bool :=
  decide (budget < s.overlap.size) ||
    if u.isEmpty then decide (0 < s.overlap.size) && GrowthSearchPacked.reduce basis s.overlap.chosen
    else !canCover d s width (budget - s.overlap.size) u

/-- Successful traversal returns the unused part of the allowance.
Both rejection and allowance exhaustion return none. -/
def fastAll {α : Type} (f : Nat → α → Option Nat) : Nat → List α → Option Nat
  | cap, [] => some cap
  | cap, a :: xs => do fastAll f (← f cap a) xs

def fastChoices (d : Tables n r t) (s : RuntimeState n r t) (u : List (Fin r)) : List (Fin n) :=
  match u.head? with
  | none => []
  | some i => (d.rowBits i).filter (eligible d.weights d.stabIncident s.overlap)

/-- Compute only those overlap entries that are actually queried. -/
def lazyBranches (d : Tables n r t) (s : RuntimeState n r t) :
    List (Fin n) → List (RuntimeState n r t)
  | [] => []
  | q :: qs => addRuntime d.stabs d.columns q s :: lazyBranches d (banRuntime q s) qs

def fastRun (d : Tables n r t) (basis : List (Fin n × BitVec n))
    (budget width : Nat) : Nat → Nat → RuntimeState n r t → Option Nat
  | _, 0, _ => none
  | 0, cap + 1, s =>
    if fastPrune d basis budget width s (fastUnsatisfied s) then some cap else none
  | fuel + 1, cap + 1, s =>
    let u := fastUnsatisfied s
    if fastPrune d basis budget width s u then some cap
    else if u.head?.isNone then none
    else fastAll (fastRun d basis budget width fuel) cap (lazyBranches d s (fastChoices d s u))

/-- Use the ordinary, Lean-generated frontier and exact same job assignment. -/
def fastSplitWorker (d : Tables n r t) (basis : List (Fin n × BitVec n))
    (budget depth : Nat) (job : SearchJob n r t) (workers : Nat)
    (owner : Fin (splitJobs d basis budget depth job).length → Fin workers)
    (w : Fin workers) (cap : Nat) : Bool :=
  let jobs := splitJobs d basis budget depth job
  let width := widthBound d
  (List.finRange jobs.length).all (fun i =>
    if owner i = w then
      let a := jobs[i]
      (fastRun d basis budget width a.1 cap a.2).isSome
    else true)

end GrowthSearchSparse
