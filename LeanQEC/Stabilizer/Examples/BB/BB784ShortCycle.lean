import LeanQEC.Stabilizer.Examples.BB.BB784Incidence
import LeanQEC.Stabilizer.GrowthSearchMoore
import LeanQEC.Stabilizer.GrowthSearchTannerCycle

/-! Every nonzero kernel support of size below 30 contains a check-distinct
incidence cycle with at most seven bits. Enumeration coverage is separate. -/
namespace BB784Incidence
open GrowthSearchIncidence GrowthSearchBounds

theorem exists_short_incidenceCycle (x : Fin 784 → ZMod 2)
    (hx : x ∈ LinearMap.ker BB784_Z.toLin')
    (nonzero : x ≠ 0) (small : (support x).card < 30) :
    ∃ k, 3 ≤ k ∧ k ≤ 7 ∧ Nonempty (IncidenceCycle BB784_Z (support x) k) := by
  classical
  have hne : (support x).Nonempty := by
    by_contra he
    apply nonzero
    funext q
    have hn : q ∉ support x := fun hm => he ⟨q, hm⟩
    simpa [support] using hn
  letI : Nonempty ↥(support x) := ⟨⟨hne.choose, hne.choose_spec⟩⟩
  obtain ⟨v, p, hp, hl⟩ := GrowthSearchMoore.exists_short_cycle
    (supportGraph BB784_Z x hx)
    (fun v => by rw [supportGraph_cubic])
    (by simpa using small)
  obtain ⟨k, hk, hb, hc⟩ := exists_incidenceCycle BB784_Z linear x hx p hp
  exact ⟨k, hk, le_trans hb hl, hc⟩

end BB784Incidence
#print axioms BB784Incidence.exists_short_incidenceCycle
