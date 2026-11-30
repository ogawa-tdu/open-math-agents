import PhaseLinking.GaussianRadius

namespace PhaseLinking

open MeasureTheory ProbabilityTheory Set

private theorem exp_rpow_integral {q : ℝ} (hq : 0 < q + 1) :
    ∫ x, x ^ q ∂expMeasure 1 = Real.Gamma (q+1) := by
  rw [expMeasure, gammaMeasure, integral_withDensity_eq_integral_toReal_smul
    (show Measurable (gammaPDF 1 1) by unfold gammaPDF; fun_prop)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have he (t : ℝ) : (gammaPDF 1 1 t).toReal • (t ^ q) =
      (Ici (0 : ℝ)).indicator (fun x => x ^ q * Real.exp (-(1*x))) t := by
    by_cases ht : 0 ≤ t
    · rw [indicator_of_mem (show t ∈ Ici 0 from ht)]
      simp [gammaPDF_of_nonneg ht, mul_comm, ENNReal.toReal_ofReal (Real.exp_nonneg _)]
    · rw [indicator_of_notMem (show t ∉ Ici 0 from ht)]
      simp [gammaPDF_of_neg (lt_of_not_ge ht)]
  simp_rw [he]
  rw [integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]
  convert Real.integral_rpow_mul_exp_neg_mul_Ioi hq (r := 1) one_pos using 1 <;> simp

theorem planar_gaussian_mean_radius :
    ∫ z : ℂ, ‖z‖ ∂stdGaussian ℂ = Real.sqrt 2 * Real.sqrt Real.pi / 2 := by
  have h : (∫ x : ℝ, Real.sqrt x ∂expMeasure 1) = Real.sqrt Real.pi / 2 := by
    simp_rw [show (fun x : ℝ => Real.sqrt x) = (fun x : ℝ => x ^ (1/2 : ℝ)) by
      funext x; exact Real.sqrt_eq_rpow x]
    rw [exp_rpow_integral (by norm_num), Real.Gamma_add_one (by norm_num)]
    rw [Real.Gamma_one_half_eq]
    rw [Real.sqrt_eq_rpow]
    ring
  rw [← half_sq_norm_stdGaussian, integral_map (by fun_prop) (by fun_prop)] at h
  simp_rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h
  rw [integral_div] at h
  have := (div_eq_iff (by positivity : Real.sqrt 2 ≠ 0)).mp h
  linarith

theorem planar_gaussian_mean_sq_radius :
    ∫ z : ℂ, ‖z‖ ^ 2 ∂stdGaussian ℂ = 2 := by
  have h := exp_rpow_integral (q := 1) (by norm_num)
  rw [← half_sq_norm_stdGaussian, integral_map (by fun_prop) (by fun_prop)] at h
  simp only [Real.rpow_one, integral_div] at h
  norm_num [Real.Gamma_add_one] at h
  linarith

end PhaseLinking
