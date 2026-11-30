import PhaseLinking.TriangleScoreLaw
import PhaseLinking.CoupledScore

/-! The exact limiting expectation of the optimized unit-weight triangle. -/

namespace PhaseLinking

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
noncomputable section

/-- Expected optimized score of a unit-weight triangle with `m` Gaussian samples per channel. -/
def triangleExpectedScore (m : ℕ) : ℝ :=
  ∫ s, optimizedScore (fun _ => 1) s ∂noiseLaw 3 m

theorem triangleExpectedScore_one : triangleExpectedScore 1 = 3 := by
  unfold triangleExpectedScore
  rw [integral_congr_ae gaussian_triangle_one_ae, integral_const]
  simp

theorem triangleExpectedScore_eq_coupled (k : ℕ) :
    triangleExpectedScore (k+2) = ∫ p, coupledScore k p ∂couplingLaw := by
  have h := congrArg (fun μ : Measure ℝ => ∫ x, x ∂μ) (gaussian_triangle_score_law k)
  rwa [integral_map (f := fun x : ℝ => x) (measurable_optimizedScore _).aemeasurable
    measurable_id.aestronglyMeasurable, integral_map (f := fun x : ℝ => x)
    (measurable_coupledScore k).aemeasurable measurable_id.aestronglyMeasurable] at h

private theorem coupled_integrable (k : ℕ) : Integrable (coupledScore k) couplingLaw :=
  (integrable_const (μ := couplingLaw) (3:ℝ)).mono' (measurable_coupledScore k).aestronglyMeasurable
    (ae_of_all _ fun p => by simpa only [Real.norm_eq_abs] using abs_coupledScore_le k p)

private theorem integral_lt_of_ae_lt {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f g : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (h : ∀ᵐ x ∂μ, f x < g x) : ∫ x, f x ∂μ < ∫ x, g x ∂μ := by
  have hs : 0 < μ (Function.support (g-f)) := by
    apply lt_of_lt_of_le (by simp : 0 < μ univ)
    exact measure_mono_ae (h.mono fun x hx _ => (sub_pos.mpr hx).ne')
  have hi := (integral_pos_iff_support_of_nonneg_ae (f := g-f)
    (h.mono fun x hx => (sub_pos.mpr hx).le) (hg.sub hf)).mpr hs
  change 0 < ∫ x, g x - f x ∂μ at hi
  rw [integral_sub hg hf] at hi
  exact sub_pos.mp hi

/-- The expectation strictly decreases at every positive sample size, including the first step. -/
theorem triangleExpectedScore_strictAnti : StrictAnti (fun k => triangleExpectedScore (k+1)) := by
  apply strictAnti_nat_of_succ_lt
  intro k
  cases k with
  | zero =>
    change triangleExpectedScore (0+2) < triangleExpectedScore 1
    rw [triangleExpectedScore_one, triangleExpectedScore_eq_coupled]
    have hs := integral_lt_of_ae_lt (coupled_integrable 0) (integrable_const (μ := couplingLaw) (3:ℝ))
      (coupling_ae_good.mono fun p hp => coupledScore_lt_three 0 p hp.2)
    simpa using hs
  | succ k =>
    change triangleExpectedScore ((k+1)+2) < triangleExpectedScore (k+2)
    rw [triangleExpectedScore_eq_coupled, triangleExpectedScore_eq_coupled]
    apply integral_lt_of_ae_lt (coupled_integrable _) (coupled_integrable _)
    exact coupling_ae_good.mono fun p hp => coupledScore_strictAnti p hp.1 hp.2 (Nat.lt_succ_self k)

/-- Many independent samples give the mean score for a uniform closure phase. -/
theorem triangleExpectedScore_tendsto :
    Tendsto triangleExpectedScore atTop (𝓝 (9 * Real.sqrt 3 / (2 * Real.pi))) := by
  let limitScore := fun p : ℝ × ℂ × ℂ => angleScore (p.2.2 / p.2.1)
  have h := tendsto_integral_of_dominated_convergence (μ := couplingLaw)
    (F := coupledScore) (f := limitScore) (fun _ => (3 : ℝ))
    (fun k => (measurable_coupledScore k).aestronglyMeasurable) (integrable_const _)
    (fun k => ae_of_all _ fun p => by simpa only [Real.norm_eq_abs] using abs_coupledScore_le k p)
    (coupling_ae_good.mono fun p hp => coupledScore_tendsto p hp.1 hp.2)
  have hm : Measurable (fun p : ℂ × ℂ => angleScore (p.2/p.1)) := by unfold angleScore; fun_prop
  have hi : ∫ p, limitScore p ∂couplingLaw = 9 * Real.sqrt 3 / (2 * Real.pi) := by
    calc
      _ = ∫ p : ℂ × ℂ, angleScore (p.2/p.1) ∂(stdGaussian ℂ).prod (stdGaussian ℂ) := by
        have hp := @measurePreserving_snd ℝ (ℂ × ℂ) _ _ unitIntervalLaw ((stdGaussian ℂ).prod (stdGaussian ℂ)) _ _
        rw [← hp.map_eq, integral_map hp.measurable.aemeasurable hm.aestronglyMeasurable]
      _ = _ := gaussian_ratio_score_integral
  rw [hi] at h
  apply (tendsto_add_atTop_iff_nat 2).mp
  simpa only [triangleExpectedScore_eq_coupled] using h

end
end PhaseLinking
