import HodgeFermatMartinelliTransitions
import HodgeFermatResidueMartinelli

/-! The normalized lifts of a point in two graph charts and the
vertical term in differentiating their projective transition. -/
namespace OMA.FermatFourfold.Pham.ResidueCharts.ProjectiveChart
open OMA.S_wp_hodge_conjecture Martinelli Filter
open scoped Topology
noncomputable section
variable (B C : ProjectiveChart) {y : V}

theorem transition_point_eq (hy : y ∈ (B.transition C).source) :
    C.point (B.transition C y) = B.point y :=
  (C.point_coord (x := B.toOpenPartialHomeomorph.symm y) hy.2).trans (B.symm_coe hy.1)

theorem transition_pivot_ne (hy : y ∈ (B.transition C).source) : B.lift y C.pivot ≠ 0 := by
  apply (diag_iff C.pivot (B.hol.2.2 y hy.1).1).mp
  change B.point y (C.pivot,C.pivot) ≠ 0
  rw [← B.symm_coe hy.1]
  exact hy.2.1

def liftScale (y : V) : ℂ := (B.lift y C.pivot)⁻¹

theorem lift_transition (hy : y ∈ (B.transition C).source) :
    C.lift (B.transition C y) = B.liftScale C y • B.lift y := by
  funext j
  rw [← C.normalized_lift, B.transition_point_eq C hy]
  change normalized C.pivot (projPt (B.lift y)) j = _
  rw [normalized_proj _ (B.transition_pivot_ne C hy)]
  simp [liftScale, div_eq_inv_mul]

/-- The derivative of the scalar gauge contributes only the target radial
direction. Both derivatives here are the derivatives of the actual graph lifts. -/
theorem lift_transition_deriv (hy : y ∈ (B.transition C).source) (v : V) :
    fderiv ℂ C.lift (B.transition C y) (fderiv ℂ (B.transition C) y v) =
      B.liftScale C y • fderiv ℂ B.lift y v + fderiv ℂ (B.liftScale C) y v • B.lift y := by
  have hB := ((B.hol.2.1 y hy.1).differentiableAt (B.hol.1.mem_nhds hy.1)).hasFDerivAt
  have hy' : B.transition C y ∈ C.target := ((B.transition C).map_source hy).1
  have hC := ((C.hol.2.1 _ hy').differentiableAt (C.hol.1.mem_nhds hy')).hasFDerivAt
  have hg : DifferentiableAt ℂ (B.liftScale C) y :=
    ((differentiableAt_apply (𝕜 := ℂ) C.pivot (B.lift y)).comp y hB.differentiableAt).inv
      (B.transition_pivot_ne C hy)
  have he : C.lift ∘ B.transition C =ᶠ[𝓝 y] fun s => B.liftScale C s • B.lift s := by
    filter_upwards [(B.transition C).open_source.mem_nhds hy] with s hs using B.lift_transition C hs
  have h := ((hC.comp y (B.transition_hol C hy).hasFDerivAt).congr_of_eventuallyEq he.symm).unique
    (hg.hasFDerivAt.smul hB)
  exact congrArg (fun T : V →L[ℂ] (Fin 6 → ℂ) => T v) h

end
end OMA.FermatFourfold.Pham.ResidueCharts.ProjectiveChart
