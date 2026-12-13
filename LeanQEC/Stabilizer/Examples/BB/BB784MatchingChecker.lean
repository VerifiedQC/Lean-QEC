import LeanQEC.Stabilizer.Examples.BB.BB784RootMatching

namespace BB784MatchingChecker
open GrowthSearchIncidence.CycleEnumeration
abbrev Witness := Nat × ((Fin 28 × Fin 14) × Bool)
abbrev Cycle := Trace (Fin 784) (Fin 392)
def matchWitness (s : Cycle) (w : Witness) : Bool :=
  match BB784CycleRoots.raw[w.1]? with
  | none => false
  | some a => decide (a.toNode.forbidden = ∅ ∧
      ∀ b ∈ a.toNode.chosen, BB784RootSymmetry.coordinate w.2 b ∈ s.bits)
def check : List Cycle → List Witness → Bool
  | [], [] => true
  | s::ss, w::ws => matchWitness s w && check ss ws
  | _, _ => false

theorem matchWitness_sound (s : Cycle) (w : Witness) (h : matchWitness s w = true) :
    ∃ g a, a ∈ BB784CycleRoots.raw ∧ a.toNode.forbidden = ∅ ∧
      ∀ b ∈ a.toNode.chosen, BB784RootSymmetry.coordinate g b ∈ s.bits := by
  unfold matchWitness at h
  split at h
  · simp at h
  · rename_i a ha
    have hm : a ∈ BB784CycleRoots.raw := List.mem_of_getElem? ha
    have hp := of_decide_eq_true h
    exact ⟨w.2, a, hm, hp⟩

theorem check_sound (ss : List Cycle) (ws : List Witness) (h : check ss ws = true) :
    ∀ s ∈ ss, ∃ g a, a ∈ BB784CycleRoots.raw ∧ a.toNode.forbidden = ∅ ∧
      ∀ b ∈ a.toNode.chosen, BB784RootSymmetry.coordinate g b ∈ s.bits := by
  induction ss generalizing ws with
  | nil => simp
  | cons s ss ih =>
    cases ws with
    | nil => simp [check] at h
    | cons w ws =>
      simp only [check, Bool.and_eq_true] at h
      intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact matchWitness_sound _ w h.1
      · exact ih ws h.2 t ht

theorem baseMatches (w0 w392 : List Witness)
    (h0 : check (BB784CycleEnumeration.cyclesAt 0) w0 = true)
    (h392 : check (BB784CycleEnumeration.cyclesAt 392) w392 = true) :
    BB784RootMatching.BaseMatches := by
  intro q hq
  rcases hq with rfl | rfl
  · exact check_sound _ _ h0
  · exact check_sound _ _ h392
end BB784MatchingChecker
#print axioms BB784MatchingChecker.baseMatches
