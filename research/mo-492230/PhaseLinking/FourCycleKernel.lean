import PhaseLinking.ScoreMixture
import PhaseLinking.CoupledScore
import PhaseLinking.PlanarGaussianRotation

/-! Conditional correlation of phase differences for two complex Gaussian projections. -/

namespace PhaseLinking

open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology ComplexConjugate
noncomputable section

private abbrev γ := stdGaussian ℂ

private def pairPath (p : ℂ × ℂ) : ℂ := conj (phaseUnit p.1) * phaseUnit p.2

private def scalarPath (r : ℝ) (p : ℂ × ℂ) : ℂ :=
  pairPath (p.1, (r : ℂ) * p.1 + (Real.sqrt (1-r^2) : ℂ) * p.2)

/-- Conditional mean four-cycle cosine at a given absolute overlap. -/
def fourCycleKernel (r : ℝ) : ℝ := ‖∫ p, scalarPath r p ∂γ.prod γ‖^2

private theorem measurable_scalarPath : Measurable (fun q : ℝ × ℂ × ℂ => scalarPath q.1 q.2) := by
  unfold scalarPath pairPath
  exact (Complex.continuous_conj.measurable.comp (measurable_phaseUnit.comp measurable_snd.fst)).mul
    (measurable_phaseUnit.comp (by fun_prop))

private theorem scalarPath_bound (r : ℝ) (p : ℂ × ℂ) : ‖scalarPath r p‖ ≤ 1 := by
  unfold scalarPath pairPath
  rw [norm_mul, Complex.norm_conj]
  exact (mul_le_mul (norm_phaseUnit_le _) (norm_phaseUnit_le _) (norm_nonneg _) zero_le_one).trans_eq
    (one_mul _)

theorem fourCycleKernel_bound (r : ℝ) : |fourCycleKernel r| ≤ 1 := by
  have h : ‖∫ p, scalarPath r p ∂γ.prod γ‖ ≤ 1 := by
    simpa using norm_integral_le_of_norm_le_const (μ := γ.prod γ) (ae_of_all _ (scalarPath_bound r))
  rw [fourCycleKernel, abs_of_nonneg (sq_nonneg _)]
  simpa using (sq_le_sq₀ (norm_nonneg _) zero_le_one).mpr h

@[fun_prop] theorem measurable_fourCycleKernel : Measurable fourCycleKernel := by
  exact (measurable_scalarPath.stronglyMeasurable.integral_prod_right' (ν := γ.prod γ)).measurable.norm.pow_const 2

private theorem scalarPath_mean_zero : (∫ p, scalarPath 0 p ∂γ.prod γ) = 0 := by
  let f := fun p : ℂ × ℂ => (-p.1, p.2)
  have hmap : (γ.prod γ).map f = γ.prod γ := by
    simpa [f] using planar_gaussian_pair_mixing (a := -1) (b := 0) (by norm_num)
  have hF : Measurable (scalarPath 0) := by unfold scalarPath pairPath; fun_prop
  have hf : Measurable f := by dsimp [f]; fun_prop
  have he (p : ℂ × ℂ) : scalarPath 0 (f p) = -scalarPath 0 p := by
    simp [scalarPath, pairPath, phaseUnit, f]
    ring
  have hinv : (∫ p, scalarPath 0 (f p) ∂γ.prod γ) = ∫ p, scalarPath 0 p ∂γ.prod γ := by
    rw [← integral_map hf.aemeasurable hF.aestronglyMeasurable, hmap]
  simp_rw [he, integral_neg] at hinv
  linear_combination -hinv / 2

theorem fourCycleKernel_tendsto {u : ℝ} (hu : u ∈ Ioo 0 1) :
    Tendsto (fun k => fourCycleKernel (overlapQuantile k u)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun k => ∫ p, scalarPath (overlapQuantile k u) p ∂γ.prod γ) atTop
      (𝓝 (∫ p, scalarPath 0 p ∂γ.prod γ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    · intro k
      exact (measurable_scalarPath.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    · exact integrable_const _
    · intro k
      exact ae_of_all _ (scalarPath_bound _)
    · have hgood : ∀ᵐ p ∂γ.prod γ, p.2 ≠ 0 :=
        measurePreserving_snd.quasiMeasurePreserving.tendsto_ae scalar_ae_ne_zero
      filter_upwards [hgood] with p hp
      have hc : ContinuousAt (fun r => scalarPath r p) 0 := by
        dsimp only [scalarPath, pairPath]
        apply continuousAt_const.mul
        unfold phaseUnit
        fun_prop (disch := simpa using hp)
      exact hc.tendsto.comp (overlapQuantile_tendsto hu)
  rw [scalarPath_mean_zero] at hlim
  simpa [fourCycleKernel] using hlim.norm.pow 2

/-- Aligning the two directions multiplies every path phasor by the same unit.
The squared norm of their mean is thus a function of the overlap alone. -/
theorem projectionPath_norm_sq {m : ℕ} (x y : SampleRow m) (hxy : inner ℂ x y ≠ 0)
    (hlt : ‖inner ℂ x y‖ / (‖x‖ * ‖y‖) < 1) :
    ‖∫ z, conj (phaseUnit (inner ℂ x z)) * phaseUnit (inner ℂ y z) ∂stdGaussian (SampleRow m)‖^2 =
      fourCycleKernel (‖inner ℂ x y‖ / (‖x‖ * ‖y‖)) := by
  let r := ‖inner ℂ x y‖ / (‖x‖ * ‖y‖)
  let t := Real.sqrt (1-r^2)
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hr1 : r < 1 := hlt
  have hrt : r^2+t^2=1 := by
    dsimp [t]
    rw [Real.sq_sqrt (by nlinarith [sq_lt_sq' (by linarith : -1 < r) hr1])]
    ring
  obtain ⟨u,v,hu,hv,huv,hp⟩ := aligned_projection_rows x y hxy
  have hpair := gaussian_correlated_pair u v hu hv hrt huv
  have hF : Measurable pairPath := by unfold pairPath; fun_prop
  have hint := congrArg (fun μ : Measure (ℂ × ℂ) => ∫ p, pairPath p ∂μ) hpair
  simp only at hint
  rw [integral_map (by fun_prop) hF.aestronglyMeasurable,
      integral_map (by fun_prop) hF.aestronglyMeasurable] at hint
  have he (z : SampleRow m) : pairPath (inner ℂ u z, inner ℂ v z) =
      phaseUnit (inner ℂ x y) * pairPath (inner ℂ x z, inner ℂ y z) := by
    simp only [pairPath, (hp z).1, (hp z).2]
    ring
  simp_rw [he, integral_const_mul] at hint
  change _ = ‖∫ p, scalarPath r p ∂γ.prod γ‖^2
  change _ = ∫ p, scalarPath r p ∂γ.prod γ at hint
  rw [← hint, norm_mul, show ‖phaseUnit (inner ℂ x y)‖ = 1 by simp [phaseUnit, hxy], one_mul]
  rfl

end
end PhaseLinking
