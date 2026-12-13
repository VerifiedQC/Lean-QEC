import LeanQEC.Stabilizer.GrowthSearchPairingGraph

namespace GrowthSearchIncidence
open GrowthSearchBounds
variable {n r : Nat}

noncomputable def supportPairings (H : Matrix (Fin r) (Fin n) (ZMod 2))
    (x : Fin n → ZMod 2) (hx : x ∈ LinearMap.ker H.toLin') (i : Fin r) :
    Pairing {v : ↥(support x) // H i v.val ≠ 0} := by
  classical
  let e : {v : ↥(support x) // H i v.val ≠ 0} ≃ ↥(support (H i) ∩ support x) :=
    { toFun := fun v => ⟨v.val.val, by simpa [support] using And.intro v.property v.val.property⟩
      invFun := fun q => ⟨⟨q.val, (Finset.mem_inter.mp q.property).2⟩,
        by simpa [support] using (Finset.mem_inter.mp q.property).1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hcard := Fintype.card_congr e
  have heven : Even (Fintype.card {v : ↥(support x) // H i v.val ≠ 0}) := by
    rw [hcard, Fintype.card_coe]
    exact kernel_row_even H x hx i
  exact Classical.choice (exists_pairing _ heven)

noncomputable def supportGraph (H : Matrix (Fin r) (Fin n) (ZMod 2))
    (x : Fin n → ZMod 2) (hx : x ∈ LinearMap.ker H.toLin') : SimpleGraph ↥(support x) :=
  pairedGraph (fun v i => H i v.val ≠ 0) (supportPairings H x hx)

theorem supportGraph_degree (H : Matrix (Fin r) (Fin n) (ZMod 2))
    (linear : LinearIncidence (fun q i => H i q ≠ 0))
    (x : Fin n → ZMod 2) (hx : x ∈ LinearMap.ker H.toLin') (v : ↥(support x))
    [hfin : Fintype ((supportGraph H x hx).neighborSet v)] :
    (supportGraph H x hx).degree v = Fintype.card {i // H i v.val ≠ 0} := by
  classical
  have hl : LinearIncidence (fun (v : ↥(support x)) i => H i v.val ≠ 0) := by
    intro a b hab c d hac hbc had hbd
    exact linear a.val b.val (fun he => hab (Subtype.ext he)) c d hac hbc had hbd
  rw [← SimpleGraph.card_neighborSet_eq_degree]
  exact @Fintype.card_congr _ _ hfin _ (checkNeighborEquiv
    (fun (v : ↥(support x)) i => H i v.val ≠ 0) (supportPairings H x hx) hl v).symm

end GrowthSearchIncidence
#print axioms GrowthSearchIncidence.supportGraph_degree
