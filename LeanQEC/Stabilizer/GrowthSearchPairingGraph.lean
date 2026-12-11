import LeanQEC.Stabilizer.GrowthSearchIncidence

/-! A pairing at each check produces a simple graph on support vertices.
Unique shared checks make the incidence-to-neighbor map bijective, so degree
is exactly column weight. Short cycles and their check labels remain separate. -/
namespace GrowthSearchIncidence
variable {V C : Type*}

noncomputable def pairedGraph (I : V → C → Prop) (ps : ∀ c, Pairing {v // I v c}) :
    SimpleGraph V where
  Adj v w := ∃ c, ∃ h : I v c, ((ps c).mate ⟨v, h⟩).val = w
  symm := by
    rintro v w ⟨c, h, he⟩
    subst w
    exact ⟨c, ((ps c).mate ⟨v, h⟩).property,
      congrArg Subtype.val ((ps c).involutive ⟨v, h⟩)⟩
  loopless := ⟨by
    rintro v ⟨c, h, he⟩
    exact (ps c).no_fixed ⟨v, h⟩ (Subtype.ext he)⟩

/-- A linear incidence structure has at most one check shared by two distinct
vertices. This prevents distinct check pairings from creating parallel edges. -/
def LinearIncidence (I : V → C → Prop) : Prop :=
  ∀ v w, v ≠ w → ∀ c d, I v c → I w c → I v d → I w d → c = d

noncomputable def checkNeighborEquiv (I : V → C → Prop)
    (ps : ∀ c, Pairing {v // I v c}) (hl : LinearIncidence I) (v : V) :
    {c // I v c} ≃ (pairedGraph I ps).neighborSet v := by
  let f : {c // I v c} → (pairedGraph I ps).neighborSet v := fun c =>
    ⟨((ps c.val).mate ⟨v, c.property⟩).val, c.val, c.property, rfl⟩
  apply Equiv.ofBijective f
  constructor
  · intro c d he
    have hm : ((ps c.val).mate ⟨v, c.property⟩).val =
        ((ps d.val).mate ⟨v, d.property⟩).val := congrArg Subtype.val he
    have hn : v ≠ ((ps c.val).mate ⟨v, c.property⟩).val := by
      intro hv
      exact (ps c.val).no_fixed ⟨v, c.property⟩ (Subtype.ext hv.symm)
    apply Subtype.ext
    exact hl v _ hn c.val d.val c.property ((ps c.val).mate ⟨v, c.property⟩).property
      d.property (hm ▸ ((ps d.val).mate ⟨v, d.property⟩).property)
  · intro w
    obtain ⟨c, h, he⟩ := w.property
    exact ⟨⟨c, h⟩, Subtype.ext he⟩

theorem pairedGraph_degree [Fintype V] [Fintype C]
    (I : V → C → Prop) [DecidableRel I]
    (ps : ∀ c, Pairing {v // I v c}) (hl : LinearIncidence I) (v : V)
    [Fintype ((pairedGraph I ps).neighborSet v)] :
    (pairedGraph I ps).degree v = Fintype.card {c // I v c} := by
  rw [← SimpleGraph.card_neighborSet_eq_degree]
  exact (Fintype.card_congr (checkNeighborEquiv I ps hl v)).symm

end GrowthSearchIncidence
#print axioms GrowthSearchIncidence.pairedGraph_degree
