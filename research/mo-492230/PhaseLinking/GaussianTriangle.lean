import PhaseLinking.AlignedTriangle
import PhaseLinking.PhaseCorrelation

/-! Conditional closure-phase correlation under a fresh isotropic Gaussian sample row. -/

namespace PhaseLinking

open MeasureTheory ProbabilityTheory

theorem conditional_triangle_phase_lower {m : ℕ} (x y : SampleRow m) (hxy : inner ℂ x y ≠ 0) :
    Real.pi / 4 * (‖inner ℂ x y‖ / (‖x‖ * ‖y‖)) ≤
      ∫ z, rowTriangleCos x y z ∂stdGaussian (SampleRow m) := by
  let r := ‖inner ℂ x y‖ / (‖x‖ * ‖y‖)
  have hr : 0 ≤ r := by dsimp [r]; positivity
  obtain ⟨u, v, hu, hv, huv, hpay⟩ := aligned_triangle_rows x y hxy
  have hr1 : r ≤ 1 := by
    have h : ‖inner ℂ u v‖ ≤ ‖u‖ * ‖v‖ := norm_inner_le_norm u v
    rw [huv, hu, hv, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr] at h
    exact h
  let a := Real.sqrt r
  let b := Real.sqrt (1-r)
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have ha2 : a^2 = r := Real.sq_sqrt hr
  have hb2 : b^2 = 1-r := Real.sq_sqrt (sub_nonneg.mpr hr1)
  have hmap := gaussian_pair_mixture u v hu hv (show a^2 + b^2 = 1 by linarith)
    (show inner ℂ u v = ((a^2 : ℝ) : ℂ) by rw [ha2]; exact huv)
  let F := fun p : ℂ × ℂ => phaseProduct p.1 p.2
  have h := congrArg (fun μ : Measure (ℂ × ℂ) => ∫ p, F p ∂μ) hmap
  rw [integral_map (by fun_prop) measurable_phaseProduct.aestronglyMeasurable,
    integral_map (by fun_prop) measurable_phaseProduct.aestronglyMeasurable] at h
  rw [integral_congr_ae hpay]
  change Real.pi / 4 * r ≤ ∫ z, F (inner ℂ u z, inner ℂ v z) ∂stdGaussian (SampleRow m)
  rw [h, ← ha2]
  exact phaseProduct_shared_lower ha hb (by linarith)

end PhaseLinking
