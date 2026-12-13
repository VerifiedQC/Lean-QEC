import LeanQEC.Stabilizer.Examples.BB.BB784SparseInput
import LeanQEC.Stabilizer.GrowthSearchSupportGraph

/-! Concrete incidence geometry needed by the pairing-graph route. No short-cycle
bound or cycle enumeration completeness is asserted here. -/
namespace BB784Incidence
open GrowthSearchIncidence GrowthSearchBounds GrowthSearchMask

/-- Sparse finite check: each column has three checks, and distinct columns
share at most one. The existing tables_correct links these lists to BB784_Z. -/
theorem sparse_geometry :
    (∀ q, (BB784SparseInput.tables.checkIncident q).length = 3) ∧
    (∀ q p, q ≠ p →
      ((BB784SparseInput.tables.checkIncident q).filter
        (fun i => i ∈ BB784SparseInput.tables.checkIncident p)).length ≤ 1) := by
  set_option maxHeartbeats 0 in
    set_option maxRecDepth 100000 in
      native_decide

theorem incident_iff (q : Fin 784) (i : Fin 392) :
    i ∈ BB784SparseInput.tables.checkIncident q ↔ BB784_Z i q ≠ 0 := by
  have hv := congrFun (congrFun BB784SparseInput.rows_eq_Z i) q
  rw [← hv, BB784SparseInput.tables_correct.2.1 q]
  simp [vector]

theorem linear : LinearIncidence (fun q i => BB784_Z i q ≠ 0) := by
  intro q p hqp i j hqi hpi hqj hpj
  let common := (BB784SparseInput.tables.checkIncident q).filter
    (fun i => i ∈ BB784SparseInput.tables.checkIncident p)
  have hc : common.toFinset.card ≤ 1 :=
    le_trans (List.toFinset_card_le common) (sparse_geometry.2 q p hqp)
  apply Finset.card_le_one.mp hc i ?_ j ?_
  · simp only [List.mem_toFinset, common, List.mem_filter, decide_eq_true_eq]
    exact ⟨(incident_iff q i).mpr hqi, (incident_iff p i).mpr hpi⟩
  · simp only [List.mem_toFinset, common, List.mem_filter, decide_eq_true_eq]
    exact ⟨(incident_iff q j).mpr hqj, (incident_iff p j).mpr hpj⟩

theorem column_weight (q : Fin 784) : Fintype.card {i // BB784_Z i q ≠ 0} = 3 := by
  rw [Fintype.card_subtype]
  have he : (Finset.univ.filter (fun i => BB784_Z i q ≠ 0)) =
      (BB784SparseInput.tables.checkIncident q).toFinset := by
    ext i
    simp [incident_iff]
  rw [he]
  have hn : (BB784SparseInput.tables.checkIncident q).Nodup := by
    rw [BB784SparseInput.tables_correct.2.1 q]
    exact List.Nodup.filter _ (List.nodup_finRange _)
  rw [List.toFinset_card_of_nodup hn, sparse_geometry.1 q]

theorem supportGraph_cubic (x : Fin 784 → ZMod 2)
    (hx : x ∈ LinearMap.ker BB784_Z.toLin') (v : ↥(support x))
    [Fintype ((supportGraph BB784_Z x hx).neighborSet v)] :
    (supportGraph BB784_Z x hx).degree v = 3 := by
  rw [supportGraph_degree BB784_Z linear x hx v, column_weight]

end BB784Incidence
#print axioms BB784Incidence.linear
#print axioms BB784Incidence.column_weight
#print axioms BB784Incidence.supportGraph_cubic
