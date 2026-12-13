import LeanQEC.Stabilizer.Examples.BB.BB784ShortCycle
import LeanQEC.Stabilizer.GrowthSearchChordless

namespace BB784Incidence
open GrowthSearchIncidence GrowthSearchBounds

/-- Both restrictions used by the root enumerator: used checks have exactly
their two cycle neighbors; unused checks touch at most one chosen bit. -/
def Chordless {x : Fin 784 → ZMod 2} {k : Nat} (c : IncidenceCycle BB784_Z (support x) k) : Prop :=
  (∀ a b, BB784_Z (c.checks a) (c.bits b) ≠ 0 →
    b = a ∨ b = nextIndex (by have := c.at_least_three; omega) a) ∧
  (∀ z, (∀ j, z ≠ c.checks j) → ∀ a b,
    BB784_Z z (c.bits a) ≠ 0 → BB784_Z z (c.bits b) ≠ 0 → a = b)

theorem exists_chordless_incidenceCycle (x : Fin 784 → ZMod 2)
    (hx : x ∈ LinearMap.ker BB784_Z.toLin')
    (nonzero : x ≠ 0) (small : (support x).card < 30) :
    ∃ k, 3 ≤ k ∧ k ≤ 7 ∧ ∃ c : IncidenceCycle BB784_Z (support x) k, Chordless c := by
  classical
  obtain ⟨k, hk, hseven, ⟨c⟩⟩ := exists_short_incidenceCycle x hx nonzero small
  let I := fun (v : ↥(support x)) i => BB784_Z i v.val ≠ 0
  let initial : IndexedTannerCycle I k :=
    { two_le := by omega
      bits := fun j => ⟨c.bits j, c.in_target j⟩
      checks := c.checks
      bits_injective := fun _ _ he => c.bits_injective (congrArg Subtype.val he)
      checks_injective := c.checks_injective
      touches_left := c.touches_left
      touches_right := c.touches_right }
  obtain ⟨l, hl, d, hm⟩ := initial.exists_minimal
  have hlinear : LinearIncidence I := by
    intro a b hab i j hai hbi haj hbj
    exact linear a.val b.val (fun he => hab (Subtype.ext he)) i j hai hbi haj hbj
  have hl3 := d.three_le I hlinear
  have hl7 : l ≤ 7 := le_trans hl hseven
  refine ⟨l, hl3, hl7, d.toIncidenceCycle BB784_Z (support x) linear, ?_, ?_⟩
  · exact d.used_check_only_neighbors hl3 hl7 hm
  · exact d.outside_check_at_most_one hl3 hl7 hm

end BB784Incidence
#print axioms BB784Incidence.exists_chordless_incidenceCycle
