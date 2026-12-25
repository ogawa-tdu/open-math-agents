import HSPRegular

/-! On the active domain the identity chart contributes a strictly positive
scalar density, and a scalar multiple of the identity to the Gram matrix. -/
noncomputable section
namespace OMA.HodgeKodaira.Pairing
open OMA.S_wp_hodge_conjecture OMA.FS OMA.FS.Projector OMA.HodgeLefschetz OMA.HodgeFiniteness
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace ContDiff
variable {n d : ℕ} {Y : Set (HSpace n)} {L B : HolLine Y d} {p : Finset (Patch L)}
variable (P : WeightedCover p) (C : ∀ i : ↥p, Chart i.val) (i j : ↥p)
variable {u : HChartSpace d}

theorem coord_self_eq (ha : u ∈ Active P i) : coord C i i =ᶠ[𝓝 u] id := by
  filter_upwards [(active_open P i).eventually_mem ha] with x hx
  obtain ⟨hk,he⟩ := transport_mem C i i (show x ∈ domain i i from ⟨hx.1,active_in_W P i hx⟩)
  exact (C i).inj (interior_subset hk) (interior_subset hx.1) he

theorem back_self (ha : u ∈ Active P i) (k : Fin d) :
    back C i i u k = axis k := by
  have he := coord_self_eq P C i ha
  rw [back,he.eq_of_nhds,id_eq,he.fderiv_eq,fderiv_id]
  rfl

theorem ratio_self (ha : u ∈ Active P i) :
    ratio P C i i u = P.ρ i (i.val.point u) := by
  have hd : u ∈ domain i i := ⟨ha.1,active_in_W P i ha⟩
  rw [ratio,if_pos hd,jac,(coord_self_eq P C i ha).fderiv_eq,fderiv_id]
  change |LinearMap.det (LinearMap.id : HChartSpace d →ₗ[ℝ] HChartSpace d)| * _ = _
  rw [LinearMap.det_id,abs_one,one_mul]

theorem ratio_nn (x : HChartSpace d) : 0 ≤ ratio P C i j x := by
  unfold ratio
  split
  · exact mul_nonneg (abs_nonneg _) (P.nn _ _)
  · exact le_rfl

theorem vol_pos (ha : u ∈ Active P i) : 0 < vol P C i u := by
  have h : 0 < ratio P C i i u := by rw [ratio_self P C i ha]; exact ha.2
  exact h.trans_le (Finset.single_le_sum (f := fun j => ratio P C i j u)
    (fun j _ => ratio_nn P C i j u) (Finset.mem_univ i))

end OMA.HodgeKodaira.Pairing
