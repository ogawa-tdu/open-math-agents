import Mathlib

/-! The squared radius of an isotropic complex Gaussian. Mathlib's normalization
assigns variance one to each real coordinate. -/

namespace PhaseLinking

open MeasureTheory ProbabilityTheory Complex Set
open scoped Real ENNReal NNReal BigOperators

private noncomputable def radialChar (t x : ℝ) : ℂ :=
  Complex.exp ((t : ℂ) * (x : ℂ) ^ 2 / 2 * I)

private theorem gaussian_sq_char (t : ℝ) :
    (∫ x, radialChar t x ∂gaussianReal 0 1) ^ 2 = 1 / (1 - (t : ℂ) * I) := by
  let b : ℂ := (1 - (t : ℂ) * I) / 2
  have hb : 0 < b.re := by simp [b, Complex.div_ofNat_re]
  have hpdf (x : ℝ) :
      gaussianPDFReal 0 1 x • radialChar t x =
        ((Real.sqrt (2 * Real.pi) : ℂ))⁻¹ * Complex.exp (-b * x ^ 2) := by
    simp only [Complex.real_smul, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero,
      Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_exp, Complex.ofReal_div,
      Complex.ofReal_neg, Complex.ofReal_pow, Complex.ofReal_ofNat, radialChar, mul_assoc,
      ← Complex.exp_add]
    congr 2
    dsimp [b]
    ring
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1 : ℝ≥0) ≠ 0)]
  simp_rw [hpdf]
  rw [integral_const_mul, mul_pow, inv_pow, integral_gaussian_sq_complex hb]
  have hpi : ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) ^ 2 = 2 * Real.pi := by
    exact_mod_cast Real.sq_sqrt (show (0:ℝ) ≤ 2 * Real.pi by positivity)
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [hpi]
  dsimp [b]
  have hn : (1 - (t : ℂ) * I) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
  field_simp [hp,hn]

private theorem charFun_exp_one (t : ℝ) :
    charFun (expMeasure 1) t = 1 / (1 - (t : ℂ) * I) := by
  rw [charFun_apply_real, expMeasure, gammaMeasure,
    integral_withDensity_eq_integral_toReal_smul (show Measurable (gammaPDF 1 1) by
      unfold gammaPDF; fun_prop)
      (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  let a : ℂ := (t : ℂ) * I - 1
  have ha : a.re < 0 := by simp [a]
  have hd (x : ℝ) :
      (gammaPDF 1 1 x).toReal • Complex.exp ((t : ℂ) * x * I) =
        (Ici (0 : ℝ)).indicator (fun x : ℝ => Complex.exp (a * x)) x := by
    by_cases hx : 0 ≤ x
    · rw [Set.indicator_of_mem (show x ∈ Ici 0 from hx)]
      simp only [gammaPDF_of_nonneg hx, Real.one_rpow, Real.Gamma_one,
        div_one, sub_self, Real.rpow_zero, mul_one, one_mul,
        ENNReal.toReal_ofReal (Real.exp_nonneg _), Complex.real_smul, Complex.ofReal_exp,
        Complex.ofReal_neg, ← Complex.exp_add]
      congr 1
      dsimp [a]
      ring
    · rw [Set.indicator_of_notMem (show x ∉ Ici 0 from hx)]
      simp [gammaPDF_of_neg (lt_of_not_ge hx)]
  simp_rw [hd]
  rw [integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
    integral_exp_mul_complex_Ioi ha]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, a]
  rw [show (t : ℂ) * I - 1 = -(1 - (t : ℂ) * I) by ring, div_neg, neg_div, neg_neg]

private theorem squared_basis_norm (v : Fin 2 → ℝ) :
    ‖∑ i, v i • Complex.orthonormalBasisOneI i‖ ^ 2 = (v 0)^2 + (v 1)^2 := by
  rw [Complex.sq_norm]
  simp [Complex.coe_orthonormalBasisOneI, Fin.sum_univ_two,
    Complex.normSq_apply, Complex.real_smul, pow_two]

/-- For the standard real-isotropic Gaussian on the complex plane, half the squared
radius has the exponential law of rate one. -/
theorem half_sq_norm_stdGaussian :
    Measure.map (fun z : ℂ => ‖z‖ ^ 2 / 2) (stdGaussian ℂ) = expMeasure 1 := by
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have hmap : Measurable (fun z : ℂ => ‖z‖ ^ 2 / 2) := by fun_prop
  let : IsProbabilityMeasure ((stdGaussian ℂ).map (fun z : ℂ => ‖z‖ ^ 2 / 2)) :=
    Measure.isProbabilityMeasure_map hmap.aemeasurable
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_exp_one, charFun_apply_real, integral_map hmap.aemeasurable (by fun_prop),
    stdGaussian_eq_map_pi_orthonormalBasis Complex.orthonormalBasisOneI,
    integral_map (Measurable.aemeasurable (by fun_prop)) (by fun_prop)]
  have he (x : Fin 2 → ℝ) :
      Complex.exp ((t : ℂ) * ((‖∑ i, x i • Complex.orthonormalBasisOneI i‖ ^ 2 / 2 : ℝ) : ℂ) * I) =
        ∏ i, radialChar t (x i) := by
    rw [squared_basis_norm, Fin.prod_univ_two]
    simp only [radialChar, ← Complex.exp_add, Complex.ofReal_div,
      Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_ofNat]
    congr 1
    ring
  simp_rw [he]
  rw [integral_fintype_prod_eq_pow]
  simpa using gaussian_sq_char t

end PhaseLinking
