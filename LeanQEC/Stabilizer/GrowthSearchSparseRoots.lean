import LeanQEC.Stabilizer.GrowthSearchSparsePolicy

namespace GrowthSearchSparse
open GrowthSearchMask
variable {n r t : ℕ}

structure Root (n r : ℕ) where
  chosen : BitVec n
  forbidden : BitVec n
  syndrome : BitVec r

def Root.toNode (a : Root n r) : GrowthSearchChecker.Node (Fin n) :=
  (⟨a.chosen, a.forbidden⟩ : PackedNode n).toNode

/-- Static tables are checked once. Forbidden bits are part of the declared
search domain; their compatibility with every target is a coverage obligation. -/
def checkedRoots (d : Tables n r t) (basis : List (Fin n × BitVec n))
    (distance fuel : ℕ) (roots : List (Root n r)) : Bool :=
  d.check && roots.all (fun a =>
    rootCheck d a.chosen a.forbidden a.syndrome &&
    (minimalSearch d basis (distance - 1) fuel
      (rootState d a.chosen a.forbidden a.syndrome)).1)

theorem checkedRoots_certificate (d : Tables n r t) (basis : List (Fin n × BitVec n))
    (distance fuel : ℕ) (roots : List (Root n r))
    (h : checkedRoots d basis distance fuel roots = true) :
    GrowthSearchCertificate.rootsCertificate (fun i => vector (d.rows i))
      (fun i => vector (d.stabs i)) (GrowthSearchPacked.reducerVectors basis)
      distance fuel (roots.map Root.toNode) = true := by
  have hh : d.check = true ∧ roots.all (fun a =>
      rootCheck d a.chosen a.forbidden a.syndrome &&
      (minimalSearch d basis (distance - 1) fuel
        (rootState d a.chosen a.forbidden a.syndrome)).1) = true := by
    simpa only [checkedRoots, Bool.and_eq_true] using h
  unfold GrowthSearchCertificate.rootsCertificate
  rw [List.all_map]
  apply List.all_eq_true.mpr
  intro a ha
  have hx := List.all_eq_true.mp hh.2 a ha
  have hx' : rootCheck d a.chosen a.forbidden a.syndrome = true ∧
      (minimalSearch d basis (distance - 1) fuel
        (rootState d a.chosen a.forbidden a.syndrome)).1 = true := by
    simpa only [Bool.and_eq_true] using hx
  have hr := hx'.1
  have hs := rootCheck_sound d a.chosen a.forbidden a.syndrome hr
  have he := minimalSearch_certificate d (d.check_sound hh.1) basis (distance - 1) fuel
    (rootState d a.chosen a.forbidden a.syndrome) hs
  have hm := hx'.2
  rw [he] at hm
  simpa only [Root.toNode, rootState, materialize_eq, State.toPacked,
    Function.comp_def] using hm

end GrowthSearchSparse
#print axioms GrowthSearchSparse.checkedRoots_certificate
