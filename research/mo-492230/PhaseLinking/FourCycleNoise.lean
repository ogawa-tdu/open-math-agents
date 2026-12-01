import PhaseLinking.FourCycleKernel
import PhaseLinking.FourCycleRows
import PhaseLinking.OverlapQuantile

/-! The mean cosine of a four-channel closure vanishes as the sample dimension grows. -/

namespace PhaseLinking

open Set Filter MeasureTheory ProbabilityTheory
open scoped ComplexConjugate InnerProductSpace Topology
noncomputable section

private theorem rowPath_bound {m : ℕ} (x y z : SampleRow m) : ‖rowPath x y z‖ ≤ 1 := by
  unfold rowPath
  rw [norm_mul, Complex.norm_conj]
  exact (mul_le_mul (norm_phaseUnit_le _) (norm_phaseUnit_le _) (norm_nonneg _) zero_le_one).trans_eq
    (one_mul _)

private theorem closure_integrable {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (x y z w : Ω → SampleRow m)
    (hx : Measurable x) (hy : Measurable y) (hz : Measurable z) (hw : Measurable w) :
    Integrable (fun p => fourRowClosure (x p) (y p) (z p) (w p)) μ := by
  apply (integrable_const (1 : ℝ)).mono'
  · unfold fourRowClosure rowPath
    fun_prop
  · filter_upwards with p
    change |(_ * _ : ℂ).re| ≤ 1
    grw [Complex.abs_re_le_norm, norm_mul, Complex.norm_conj, rowPath_bound, rowPath_bound, one_mul]

private theorem conditional_fourClosure {m : ℕ} (x y : SampleRow m) :
    (∫ p, fourRowClosure x y p.1 p.2 ∂(stdGaussian (SampleRow m)).prod (stdGaussian (SampleRow m))) =
    ‖∫ z, rowPath x y z ∂stdGaussian (SampleRow m)‖^2 := by
  let μ := stdGaussian (SampleRow m)
  have hm : Measurable (rowPath x y) := by
    unfold rowPath
    exact (Complex.continuous_conj.measurable.comp (measurable_phaseUnit.comp (by fun_prop))).mul
      (measurable_phaseUnit.comp (by fun_prop))
  have hi : Integrable (rowPath x y) μ :=
    (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable (ae_of_all _ (rowPath_bound x y))
  have hinner (z w : SampleRow m) : fourRowClosure x y z w = ⟪rowPath x y z, rowPath x y w⟫_ℝ := by
    rw [real_inner_comm, real_inner_eq_re_inner ℂ, RCLike.inner_apply]
    rfl
  rw [integral_prod _ (closure_integrable _ _ _ _ _ (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop))]
  simp_rw [hinner]
  change (∫ z, ∫ w, ⟪rowPath x y z, rowPath x y w⟫_ℝ ∂μ ∂μ) = _
  simp_rw [integral_inner hi]
  simp_rw [real_inner_comm (∫ z, rowPath x y z ∂μ) (rowPath x y _)]
  rw [integral_inner hi]
  exact real_inner_self_eq_norm_sq _

/-- Exact bounded scalar mixture for the mean cosine of a four-channel closure. -/
theorem fourCycleMean_eq_quantile (k : ℕ) :
    fourCycleMean (k+2) = ∫ u, fourCycleKernel (overlapQuantile k u) ∂unitIntervalLaw := by
  let μ := stdGaussian (SampleRow (k+2))
  rw [fourCycleMean_eq_rows, integral_prod _ (closure_integrable _ _ _ _ _ (by fun_prop)
    (by fun_prop) (by fun_prop) (by fun_prop))]
  calc
    _ = ∫ _ : SampleRow (k+2), (∫ u, fourCycleKernel (overlapQuantile k u) ∂unitIntervalLaw) ∂μ := by
      apply integral_congr_ae
      filter_upwards [gaussian_row_ae_ne_zero (k+1)] with x hx
      rw [integral_prod _ (closure_integrable _ _ _ _ _ (by fun_prop) (by fun_prop)
        (by fun_prop) (by fun_prop))]
      let r := fun y : SampleRow (k+2) => ‖inner ℂ x y‖ / (‖x‖ * ‖y‖)
      have hr : Measurable r := by dsimp [r]; fun_prop
      have hq : Measurable (overlapQuantile k) := by unfold overlapQuantile; fun_prop
      calc
        _ = ∫ y, fourCycleKernel (r y) ∂μ := by
          apply integral_congr_ae
          filter_upwards [inner_row_ae_ne_zero hx, overlap_ae_mem_Ioo k hx] with y hy hxy
          rw [conditional_fourClosure]
          exact projectionPath_norm_sq x y hy hxy.2
        _ = _ := by
          rw [← integral_map hr.aemeasurable measurable_fourCycleKernel.aestronglyMeasurable,
            overlap_quantile_law k hx, integral_map hq.aemeasurable measurable_fourCycleKernel.aestronglyMeasurable]
    _ = _ := by simp [μ]

/-- The first genuinely four-channel term in the trace moment goes to zero. -/
theorem fourCycleMean_tendsto : Tendsto fourCycleMean atTop (𝓝 0) := by
  apply (tendsto_add_atTop_iff_nat 2).mp
  simp_rw [fourCycleMean_eq_quantile]
  have hzero : (∫ _ : ℝ, (0 : ℝ) ∂unitIntervalLaw) = 0 := by simp
  rw [← hzero]
  apply tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
  · intro k
    exact (measurable_fourCycleKernel.comp (show Measurable (overlapQuantile k) by
      unfold overlapQuantile; fun_prop)).aestronglyMeasurable
  · exact integrable_const _
  · intro k
    exact ae_of_all _ fun u => fourCycleKernel_bound _
  · filter_upwards [uniform_ae_interior] with u hu
    exact fourCycleKernel_tendsto hu

end
end PhaseLinking
