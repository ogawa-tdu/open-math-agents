import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic

/-! # The normal-circle integral of the projective Fermat double pole

Scaling the five affine coordinates by `z` contributes the radial factor
`z^4/(z^3-1)^2`. The positive normal circle about 1 encloses a double pole.
Its integral divided by `2πi` is `2/9`.
-/

namespace OMA.FermatFourfold.Pham

noncomputable section

/-- Normal factor in the pullback of the projective five-form. -/
def radialKernel (z : ℂ) : ℂ := z ^ 4 / (z ^ 3 - 1) ^ 2

private def regularFactor (z : ℂ) : ℂ := z ^ 4 / (z ^ 2 + z + 1) ^ 2

private theorem quadratic_ne_zero {R : ℝ} (hsmall : R ≤ 1 / 2)
    {z : ℂ} (hz : z ∈ Metric.closedBall (1 : ℂ) R) : z ^ 2 + z + 1 ≠ 0 := by
  have hnorm : ‖z - 1‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hz
  have hx := (abs_le.mp (Complex.abs_re_le_norm (z - 1))).1
  simp only [Complex.sub_re, Complex.one_re] at hx
  have hpos : 0 < z.re := by linarith
  intro he
  have him := congrArg Complex.im he
  have hre := congrArg Complex.re he
  simp only [pow_two, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im, add_zero] at him hre
  have hzero : (2 * z.re + 1) * z.im = 0 := by linarith
  have hi : z.im = 0 := (mul_eq_zero.mp hzero).resolve_left (by positivity)
  rw [hi] at hre
  nlinarith [sq_nonneg z.re]

/-- The normal circle stays in the projective complement throughout the small-radius range. -/
theorem radial_cubic_ne_one {R : ℝ} (hR : 0 < R) (hsmall : R ≤ 1 / 2)
    {z : ℂ} (hz : z ∈ Metric.sphere (1 : ℂ) R) : z ^ 3 ≠ 1 := by
  have hquad := quadratic_ne_zero hsmall (Metric.sphere_subset_closedBall hz)
  have hcenter : z ≠ 1 := by
    rintro rfl
    simp [(ne_of_gt hR).symm] at hz
  intro he
  apply (mul_ne_zero (sub_ne_zero.mpr hcenter) hquad)
  linear_combination he

private theorem regular_differentiable {R : ℝ} (hsmall : R ≤ 1 / 2) :
    DifferentiableOn ℂ regularFactor (Metric.closedBall (1 : ℂ) R) := by
  intro z hz
  apply DifferentiableAt.differentiableWithinAt
  exact ((differentiableAt_id.pow 4).div
    (((differentiableAt_id.pow 2).add differentiableAt_id).add_const 1 |>.pow 2)
    (pow_ne_zero _ (quadratic_ne_zero hsmall hz)))

private theorem deriv_regular : deriv regularFactor 1 = (2 / 9 : ℂ) := by
  have hd := ((hasDerivAt_id (1 : ℂ)).pow 4).div
    (((((hasDerivAt_id (1 : ℂ)).pow 2).add (hasDerivAt_id _)).add_const 1).pow 2)
    (by norm_num : ((1 : ℂ) ^ 2 + 1 + 1) ^ 2 ≠ 0)
  unfold regularFactor
  change HasDerivAt (fun z : ℂ => z ^ 4 / (z ^ 2 + z + 1) ^ 2) _ 1 at hd
  rw [hd.deriv]
  norm_num [Pi.pow_apply, Pi.add_apply]

/-- The unnormalized contour uses the counterclockwise orientation of `circleIntegral`. -/
theorem radialKernel_integral (R : ℝ) (hR : 0 < R) (hsmall : R ≤ 1 / 2) :
    circleIntegral radialKernel 1 R = (2 * Real.pi * Complex.I) * (2 / 9 : ℂ) := by
  calc
    _ = circleIntegral (fun z : ℂ => (1 / (z - 1) ^ 2) • regularFactor z) 1 R := by
      apply circleIntegral.integral_congr hR.le
      intro z _
      simp only [radialKernel, regularFactor, smul_eq_mul]
      rw [show z ^ 3 - 1 = (z - 1) * (z ^ 2 + z + 1) by ring, mul_pow]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ = _ := by
      rw [DifferentiableOn.deriv_eq_smul_circleIntegral hR (regular_differentiable hsmall),
        deriv_regular, smul_eq_mul]

/-- Leray's `1/(2πi)` normalization gives the scalar relating the radial tube to the
Euler contraction on the affine fiber. -/
theorem radialKernel_normalized_integral (R : ℝ) (hR : 0 < R) (hsmall : R ≤ 1 / 2) :
    circleIntegral radialKernel 1 R / (2 * Real.pi * Complex.I) = (2 / 9 : ℂ) := by
  rw [radialKernel_integral R hR hsmall]
  exact mul_div_cancel_left₀ _ Complex.two_pi_I_ne_zero

/-- The normalized logarithmic derivative of the defining equation along the circle
equals one. Thus the chosen radial coordinate links the Fermat fiber once positively. -/
theorem radial_cubic_linking_integral (R : ℝ) (hR : 0 < R) (hsmall : R ≤ 1 / 2) :
    circleIntegral (fun z : ℂ => 3 * z ^ 2 / (z ^ 3 - 1)) 1 R /
      (2 * Real.pi * Complex.I) = 1 := by
  let g : ℂ → ℂ := fun z => 3 * z ^ 2 / (z ^ 2 + z + 1)
  have hg : DifferentiableOn ℂ g (Metric.closedBall 1 R) := by
    intro z hz
    have hid : DifferentiableAt ℂ (fun s : ℂ => s) z := differentiableAt_id
    have hnum : DifferentiableAt ℂ (fun s : ℂ => 3 * s ^ 2) z := (hid.pow 2).const_mul 3
    have hden : DifferentiableAt ℂ (fun s : ℂ => s ^ 2 + s + 1) z :=
      ((hid.pow 2).add hid).add_const 1
    exact (hnum.div hden (quadratic_ne_zero hsmall hz)).differentiableWithinAt
  have he : circleIntegral (fun z : ℂ => 3 * z ^ 2 / (z ^ 3 - 1)) 1 R =
      circleIntegral (fun z : ℂ => (z - 1)⁻¹ • g z) 1 R := by
    apply circleIntegral.integral_congr hR.le
    intro z _
    simp only [g, smul_eq_mul, show z ^ 3 - 1 = (z - 1) * (z ^ 2 + z + 1) by ring,
      div_eq_mul_inv, mul_inv_rev]
    ring
  rw [he, hg.circleIntegral_sub_inv_smul (Metric.mem_ball_self hR)]
  norm_num [g, smul_eq_mul, Complex.two_pi_I_ne_zero]

end
end OMA.FermatFourfold.Pham
