import HodgeFermatMartinelliLocalDiagonal
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-! Convolve the locally integrable Martinelli vector with the input coefficient.
Differentiation in the output variable falls on the compactly supported input. -/
namespace OMA.FermatFourfold.Pham.Martinelli
open MeasureTheory
open scoped Convolution ContDiff
noncomputable section

private abbrev mult := ContinuousLinearMap.mul ℝ ℂ

def localCoefficient (i : Fin 4) (f : V → ℂ) (a : V) : ℂ :=
  (6 / (Real.pi : ℂ)^4) * ((coefficient i) ⋆[mult, volume] f) a

theorem localCoefficient_smooth (i : Fin 4) {f : V → ℂ} {n : ℕ∞}
    (hf : ContDiff ℝ n f) (hs : HasCompactSupport f) : ContDiff ℝ n (localCoefficient i f) :=
  contDiff_const.mul (hs.contDiff_convolution_right mult (coefficient_locallyIntegrable i) hf)

private theorem conv_direction (i : Fin 4) {f : V → ℂ} (hf : ContDiff ℝ 1 f)
    (hs : HasCompactSupport f) (a w : V) :
    fderiv ℝ ((coefficient i) ⋆[mult, volume] f) a w =
      ∫ y, coefficient i (a-y) * fderiv ℝ f y w := by
  rw [(hs.hasFDerivAt_convolution_right mult (coefficient_locallyIntegrable i) hf a).fderiv,
    convolution_precompR_apply mult (coefficient_locallyIntegrable i) (hs.fderiv ℝ)
      (hf.continuous_fderiv one_ne_zero), ← convolution_flip]
  rfl

private theorem direction_integrable (i : Fin 4) {f : V → ℂ} (hf : ContDiff ℝ 1 f)
    (hs : HasCompactSupport f) (a w : V) :
    Integrable (fun y => coefficient i (a-y) * fderiv ℝ f y w) := by
  have h := (hs.fderiv_apply ℝ w).convolutionExists_right mult (coefficient_locallyIntegrable i)
    ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const) a
  exact h.integrable_swap

private theorem coefficient_sub_rev (i : Fin 4) (a y : V) :
    coefficient i (a-y) = -coefficient i (y-a) := by
  have odd (z : V) : coefficient i (-z) = -coefficient i z := by
    simp only [coefficient, radiusSq, Pi.neg_apply, star_neg, norm_neg, neg_div]
  simpa only [neg_sub] using odd (y-a)

theorem wirtinger_localCoefficient (i : Fin 4) {f : V → ℂ} (hf : ContDiff ℝ 1 f)
    (hs : HasCompactSupport f) (a : V) :
    wirtinger (localCoefficient i f) a i =
      -(6 / (Real.pi : ℂ)^4) * ∫ y, coefficient i (y-a) * wirtinger f y i := by
  let A (w : V) (y : V) := coefficient i (a-y) * fderiv ℝ f y w
  let u : V := Pi.single i 1
  let v : V := Pi.single i Complex.I
  have hmean : (∫ y, (A u y + Complex.I * A v y) / 2) =
      ((∫ y, A u y) + Complex.I * ∫ y, A v y) / 2 := by
    rw [integral_div, integral_add (direction_integrable i hf hs a u)
      ((direction_integrable i hf hs a v).const_mul _), integral_const_mul]
  have hpoint (y : V) : (A u y + Complex.I * A v y) / 2 =
      -(coefficient i (y-a) * wirtinger f y i) := by
    dsimp [A,u,v,wirtinger]
    rw [coefficient_sub_rev]
    ring
  have hd := (hs.hasFDerivAt_convolution_right mult (coefficient_locallyIntegrable i) hf a)
  have hd' := (hd.differentiableAt.hasFDerivAt.const_mul (6 / (Real.pi : ℂ)^4)).fderiv
  conv_lhs => unfold wirtinger localCoefficient
  simp only [hd', conv_direction i hf hs,
    _root_.smul_apply, smul_eq_mul]
  change (_ * (∫ y, A u y) + Complex.I * (_ * ∫ y, A v y)) / 2 = _
  rw [show (6 / (Real.pi : ℂ)^4 * (∫ y, A u y) + Complex.I *
    (6 / (Real.pi : ℂ)^4 * ∫ y, A v y)) / 2 =
    (6 / (Real.pi : ℂ)^4) * (((∫ y, A u y) + Complex.I * ∫ y, A v y) / 2) by ring,
    ← hmean]
  simp only [hpoint, integral_neg]
  ring

theorem localCoefficient_divergence {f : V → ℂ} (hf : ContDiff ℝ 1 f)
    (hs : HasCompactSupport f) (a : V) :
    (∑ i, wirtinger (localCoefficient i f) a i) = f a := by
  simp only [wirtinger_localCoefficient _ hf hs, ← Finset.mul_sum]
  exact distributional_divergence_at a hf hs

end
end OMA.FermatFourfold.Pham.Martinelli
