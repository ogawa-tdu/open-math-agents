import HodgeFermatResidueLineFrame
import HodgeFermatResidueTopObstruction

/-! The (3,1) piece obtained by deleting the (4,0) term fails the actual
closedness test. The obstruction is visible on a single projective line. -/
namespace OMA.FermatFourfold.Pham.CanonicalVanishing.LineChart
open OMA.S_wp_hodge_conjecture GlobalResidue Filter
open scoped Topology
noncomputable section
attribute [local irreducible] form correction holomorphicComponent TopCoefficient.volume
set_option maxRecDepth 4096

private def coefficient (y : Four) := (3:ℂ) * correctionCoefficient (lift y) / (branch y)^2

private theorem coefficient_diff {y : Four} (hy : y ∈ domain) : DifferentiableAt ℝ coefficient y := by
  have hm : (GlobalResidue.mass (lift y) : ℂ) ≠ 0 := by
    exact_mod_cast mt (mass_eq_zero_iff _).mp (lift_ne y)
  have dM : ContDiff ℝ 1 (fun z : V => (GlobalResidue.mass z : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (mass_smooth 1)
  have h : DifferentiableAt ℝ correctionCoefficient (lift y) := by
    unfold correctionCoefficient
    have dN : ContDiff ℝ 1 (fun z : V => (-2/9:ℂ) * contraction z) :=
      contDiff_const.mul (contraction_smooth 1)
    simp only [div_eq_mul_inv]
    exact (dN.contDiffAt.mul ((dM.pow 2).contDiffAt.fun_inv (pow_ne_zero _ hm))).differentiableAt (by simp)
  have h1 : DifferentiableAt ℝ (fun t => (3:ℂ) * correctionCoefficient (lift t)) y :=
    ((hasFDerivAt_const (𝕜 := ℝ) (3:ℂ) y).differentiableAt).mul
      (h.comp y (((lift_smoothAt hy 1).restrict_scalars ℝ).differentiableAt (by simp)))
  have h2 : ContDiffAt ℝ 1 (fun t => (branch t)^2) y := ((branch_smoothAt hy 1).restrict_scalars ℝ).pow 2
  unfold coefficient
  simp only [div_eq_mul_inv]
  exact h1.mul ((h2.fun_inv (pow_ne_zero 2 (branch_ne hy))).differentiableAt (by simp))

private theorem pull_eq {y : Four} (hy : y ∈ domain) :
    (fun t => (correction (projPt (lift t))).compContinuousLinearMap
      (fderiv ℝ (fun t' => projPt (lift t')) t)) =ᶠ[𝓝 y]
      fun t => coefficient t • TopCoefficient.volume.restrictScalars ℝ := by
  filter_upwards [domain_open.mem_nhds hy] with t ht
  apply ContinuousAlternatingMap.ext
  intro v
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.coe_restrictScalars,TopCoefficient.volume_apply]
  have h := correction_pullback (g := lift) (lift_ne t)
    (((lift_smoothAt ht 1).restrict_scalars ℝ).differentiableAt (by simp)) v
  exact h.trans (chart_correction_value ht v)

private theorem parameter_diff (t : ℂ) : DifferentiableAt ℂ parameter t := by
  apply differentiableAt_pi.mpr
  intro i
  fin_cases i <;> simp [parameter]
  fun_prop

theorem raw_component_not_offDiagonal : ¬ OffDiagonalTest cubic 4 2 form := by
  intro ht
  have h (t : ℂ) := coefficient_holomorphic_of_test ht hol_lift (parameter_mem t)
    ((ClosedChart.proj_smoothAt 2 (lift_ne _)).comp _
      ((lift_smoothAt (parameter_mem t) 2).restrict_scalars ℝ))
    (coefficient_diff (parameter_mem t)) (pull_eq (parameter_mem t))
  apply correctionCoefficient_line_not_holomorphic
  have hm : (fun t : ℂ => correctionCoefficient (lineBase + t • lineDirection)) =
      fun t => (12:ℂ) * coefficient (parameter t) := by
    funext t
    have hr : radicand (parameter t) = 1 := by simp [radicand,parameter,Fin.sum_univ_succ]; ring
    simp only [coefficient,lift_parameter,branch,hr,ClosedChart.cubeRoot,Complex.one_cpow,mul_one]
    ring
  rw [hm]
  exact fun t => ((hasFDerivAt_const (𝕜 := ℂ) (12:ℂ) t).differentiableAt).mul ((h t).comp t (parameter_diff t))

end
end OMA.FermatFourfold.Pham.CanonicalVanishing.LineChart
