import LeanQEC.Stabilizer.GrowthSearchBounds
import LeanQEC.Stabilizer.GrowthSearchChecker

/-! A one-sided, executable row-space membership certificate for pruning.
Each reducer row must be proved to belong to the stabilizer space. A true result
certifies membership; a false result is inconclusive. Echelon completeness is not
assumed by the soundness proof, so malformed pivot ordering cannot cause a false
exclusion. -/
namespace GrowthSearchTriviality
open GrowthSearchBounds GrowthSearchChecker

variable {n : ℕ}

abbrev ReducerRow (n : ℕ) := Fin n × (Fin n → ZMod 2)

def reducesToZero : List (ReducerRow n) → (Fin n → ZMod 2) → Bool
  | [], x => decide (∀ q, x q = 0)
  | (pivot, row) :: rest, x =>
    reducesToZero rest (if x pivot = 0 then x else x + row)

/-- Soundness does not require that the supplied rows span the whole space. -/
theorem reducesToZero_sound (S : Submodule (ZMod 2) (Fin n → ZMod 2))
    (basis : List (ReducerRow n))
    (hb : ∀ b ∈ basis, b.2 ∈ S) (x : Fin n → ZMod 2)
    (h : reducesToZero basis x = true) : x ∈ S := by
  induction basis generalizing x with
  | nil =>
    have hz : ∀ q, x q = 0 := of_decide_eq_true h
    have hx : x = 0 := funext hz
    exact hx ▸ S.zero_mem
  | cons b rest ih =>
    have ht : ∀ a ∈ rest, a.2 ∈ S := fun a ha => hb a (List.mem_cons_of_mem b ha)
    have hr : b.2 ∈ S := hb b (List.mem_cons_self ..)
    by_cases hp : x b.1 = 0
    · exact ih ht x (by simpa [reducesToZero, hp] using h)
    · have hsum := ih ht (x + b.2) (by simpa [reducesToZero, hp] using h)
      simpa using S.sub_mem hsum hr

def supportVector (chosen : Finset (Fin n)) : Fin n → ZMod 2 :=
  fun q => if q ∈ chosen then 1 else 0

@[simp] theorem support_supportVector (chosen : Finset (Fin n)) :
    support (supportVector chosen) = chosen := by
  ext q
  simp [support, supportVector]

def trivialPrune (basis : List (ReducerRow n)) (s : Node (Fin n)) : Bool :=
  decide s.chosen.Nonempty && reducesToZero basis (supportVector s.chosen)

/-- A minimum logical support cannot contain a nonempty stabilizer support.
This permits early pruning even when the stabilizer is a sum of generator rows. -/
theorem trivialPrune_sound
    (K S : Submodule (ZMod 2) (Fin n → ZMod 2)) (hSK : S ≤ K)
    (basis : List (ReducerRow n)) (hb : ∀ b ∈ basis, b.2 ∈ S)
    (x : Fin n → ZMod 2) (hx : MinimalLogical K S x)
    (s : Node (Fin n)) (hs : Compatible s (support x)) :
    trivialPrune basis s = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  have hh : s.chosen.Nonempty ∧ reducesToZero basis (supportVector s.chosen) = true := by
    simpa [trivialPrune] using h
  have hne : s.chosen.Nonempty := hh.1
  have hv := reducesToZero_sound S basis hb (supportVector s.chosen) hh.2
  have hov := minimal_logical_overlap K S hSK x hx (supportVector s.chosen) hv
  rw [support_supportVector, Finset.inter_eq_right.mpr hs.1] at hov
  have hw : hammingNorm (supportVector s.chosen) = s.chosen.card := by
    change (support (supportVector s.chosen)).card = s.chosen.card
    rw [support_supportVector]
  rw [hw] at hov
  have hp := Finset.card_pos.mpr hne
  omega

end GrowthSearchTriviality
#print axioms GrowthSearchTriviality.reducesToZero_sound
#print axioms GrowthSearchTriviality.trivialPrune_sound
