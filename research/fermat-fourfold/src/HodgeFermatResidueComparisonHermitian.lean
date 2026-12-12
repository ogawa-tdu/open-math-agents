import HodgeFermatResidueComparisonChart
import HodgeFermatGlobalResidueMeridian

/-! # Exact affine representative of the Hermitian-normal residue -/
namespace OMA.FermatFourfold.Pham.AffineTransgression
noncomputable section
set_option maxRecDepth 4096

private def liftLinear : V →L[ℝ] MovingResidue.Vector :=
  ContinuousLinearMap.pi (Fin.lastCases 0
    (fun i => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℂ) i))

private theorem liftLinear_apply (y : V) : liftLinear y = tangentLift y := by
  funext j
  induction j using Fin.lastCases with
  | last => simp only [liftLinear,ContinuousLinearMap.pi_apply,Fin.lastCases_last,zero_apply,
      tangentLift,Fin.snoc_last]
  | cast i => simp only [liftLinear,ContinuousLinearMap.pi_apply,Fin.lastCases_castSucc,
      ContinuousLinearMap.proj_apply,tangentLift,Fin.snoc_castSucc]

private theorem chart_eq : chartLift = fun y => chartLift 0 + liftLinear y := by
  funext y j
  rw [liftLinear_apply]
  induction j using Fin.lastCases with
  | last => simp only [chartLift,tangentLift,Fin.snoc_last,Pi.add_apply,add_zero]
  | cast i => simp only [chartLift,tangentLift,Fin.snoc_castSucc,Pi.add_apply,Pi.zero_apply,zero_add]

theorem chartLift_contDiff (r : ℕ) : ContDiff ℝ r chartLift := by
  have h : ContDiff ℝ r (fun y => chartLift 0 + liftLinear y) := contDiff_const.add liftLinear.contDiff
  exact chart_eq ▸ h

theorem chartLift_fderiv (y v : V) : fderiv ℝ chartLift y v = tangentLift v := by
  have h : HasFDerivAt chartLift liftLinear y := by
    rw [chart_eq]
    exact liftLinear.hasFDerivAt.const_add _
  rw [h.fderiv,liftLinear_apply]

theorem chartLift_ne_zero (y : V) : chartLift y ≠ 0 := by
  intro he
  have h := congrFun he (Fin.last 5)
  simp only [chartLift,Fin.snoc_last,Pi.zero_apply] at h
  norm_num at h

def hermitianDirection (y : V) := GlobalResidue.normalized (chartLift y)
def hermitianTangent := chartTangent hermitianDirection

theorem hermitianDirection_smooth (r : ℕ) : ContDiff ℝ r hermitianDirection := by
  apply contDiff_iff_contDiffAt.mpr
  intro y
  exact (GlobalResidue.normalized_smoothAt r _ (chartLift_ne_zero y)).comp y (chartLift_contDiff r).contDiffAt

theorem hermitianTangent_smooth (r : ℕ) : ContDiff ℝ r hermitianTangent :=
  chartTangent_smooth hermitianDirection (hermitianDirection_smooth r)

private theorem hermitianDirection_deriv (y v : V) : fderiv ℝ hermitianDirection y v =
    fderiv ℝ GlobalResidue.normalized (chartLift y) (tangentLift v) := by
  change fderiv ℝ (GlobalResidue.normalized ∘ chartLift) y v = _
  rw [fderiv_comp y (GlobalResidue.normalized_differentiableAt _ (chartLift_ne_zero y))
    ((chartLift_contDiff 1).differentiable (by norm_num) y)]
  change fderiv ℝ GlobalResidue.normalized _ (fderiv ℝ chartLift y v) = _
  rw [chartLift_fderiv]

/-- The full moving-normal residue and the affine Euler residue differ
on the fibre by the actual exterior derivative of the displayed smooth
three-form. The two summands on the left have types (3,1) and (4,0). -/
theorem hermitian_mixed_eq_radial_add_exact (y : V) (v : Tangents) (hy : (∑ i, y i^3) = 1)
    (hv : ∀ j, (∑ i, y i^2 * v j i) = 0) :
    GlobalResidue.homogeneous (chartLift y) (fun j => tangentLift (v j)) +
      GlobalResidue.holomorphicComponent (chartLift y) (fun j => tangentLift (v j)) =
      (2/9 : ℂ) * frameDet y v + extDeriv (primitive hermitianTangent) y v := by
  have he := homogeneous_coefficient_eq_exact hermitianDirection (hermitianDirection_smooth 1)
    (fun x => GlobalResidue.normalized_first _ (chartLift_ne_zero x)) y v hy hv
  rw [← GlobalResidue.normalized_coefficient _ (chartLift_ne_zero y)]
  simp_rw [hermitianDirection_deriv] at he
  exact he

end
end OMA.FermatFourfold.Pham.AffineTransgression
