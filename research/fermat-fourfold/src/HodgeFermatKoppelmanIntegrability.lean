import HodgeFermatKoppelmanProjective
import HodgeFermatKoppelmanSingularityBound

/-! Absolute convergence through the diagonal of the evaluated Leray kernel
against a continuous top-form coefficient in a Fermat chart. -/
namespace OMA.FermatFourfold.Pham.KoppelmanOff
open ResidueCharts Martinelli MeasureTheory Metric KoppelmanLeray
noncomputable section
set_option maxRecDepth 4096

theorem residueFactor_continuousOn (A : ProjectiveChart) :
    ContinuousOn (residueFactor A) A.target := by
  have hs : ContinuousOn (solvedValue A) A.target :=
    (continuous_apply (A.pivot.succAbove A.solved)).comp_continuousOn A.hol.2.1.continuousOn
  exact continuousOn_const.div (continuousOn_const.mul (hs.pow 2))
    (fun a ha => mul_ne_zero (by norm_num) (pow_ne_zero _ (solvedValue_ne A ha)))

theorem lerayChartForm_source_integrable (A : ProjectiveChart) {x : V} (hx : x ∈ A.target)
    {φ : V → ℂ} (hφ : ContinuousOn φ A.target) (v : Fin 3 → V) :
    ∃ r > 0, closedBall x r ⊆ A.target ∧ IntegrableOn
      (fun y => φ y * lerayChartForm A A y x v) (ball x r) := by
  let u (i : Fin 3) := star (fderiv ℝ A.lift x (v i))
  obtain ⟨r,hr,hsub,hI⟩ := kernel_source_integrable A hx u
  have hK : closedBall x (r/2) ⊆ ball x r := closedBall_subset_ball (by linarith)
  have hT := hK.trans hsub
  refine ⟨r/2, by positivity, hT, ?_⟩
  have hI' := hI.mono_set (ball_subset_closedBall.trans hK)
  have hW : ContinuousOn (fun y => φ y * (-6 * residueFactor A y)) (closedBall x (r/2)) :=
    (hφ.mono hT).mul (continuousOn_const.mul ((residueFactor_continuousOn A).mono hT))
  have h := hI'.continuousOn_mul_of_subset hW (isCompact_closedBall x (r/2)) measurableSet_ball
    ball_subset_closedBall
  change IntegrableOn (fun y => φ y * ((-6 * residueFactor A y) *
    polarizedKernel A.pivot (A.lift y) (A.lift x) (star (A.lift x)) u)) (ball x (r/2))
  simpa only [mul_assoc] using h

end
end OMA.FermatFourfold.Pham.KoppelmanOff
