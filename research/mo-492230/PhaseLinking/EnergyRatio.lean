import PhaseLinking.Threshold

/-! Normalizing a pair of independent exponential energies gives a uniform fraction. -/

namespace PhaseLinking

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

private local instance : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos

private theorem exp_one_Iic {a : ℝ} (ha : 0 ≤ a) :
    expMeasure 1 (Iic a) = ENNReal.ofReal (1 - Real.exp (-a)) := by
  rw [← ENNReal.ofReal_toReal (measure_ne_top (expMeasure 1) _), ← measureReal_def, ← cdf_eq_real,
    cdf_expMeasure_eq one_pos, if_pos ha, one_mul]

private theorem exp_one_Ioi {a : ℝ} (ha : 0 ≤ a) :
    expMeasure 1 (Ioi a) = ENNReal.ofReal (Real.exp (-a)) := by
  rw [← compl_Iic, prob_compl_eq_one_sub measurableSet_Iic, exp_one_Iic ha,
    ENNReal.ofReal_sub _ (Real.exp_pos _).le, ENNReal.ofReal_one]
  apply ENNReal.sub_sub_cancel (by simp)
  exact_mod_cast (show ENNReal.ofReal (Real.exp (-a)) ≤ ENNReal.ofReal 1 from
    ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr (by linarith)))

private theorem exp_one_ae_pos : ∀ᵐ x ∂expMeasure 1, 0 < x := by
  have h : expMeasure 1 (Iic 0) = 0 := by simp [exp_one_Iic]
  change Ioi 0 ∈ ae (expMeasure 1)
  simpa only [compl_Iic] using compl_mem_ae_iff.mpr h

private theorem exponential_laplace {k : ℝ} (hk : 0 ≤ k) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (-(k*x))) ∂expMeasure 1 = ENNReal.ofReal (1 / (1 + k)) := by
  have hk' : 0 < 1 + k := by linarith
  change ∫⁻ x, _ ∂volume.withDensity (exponentialPDF 1) = _
  rw [lintegral_withDensity_eq_lintegral_mul volume (by unfold exponentialPDF; fun_prop) (by fun_prop)]
  calc
    _ = ∫⁻ x, ENNReal.ofReal (1 / (1 + k)) * exponentialPDF (1 + k) x := by
      apply lintegral_congr
      intro x
      by_cases hx : 0 ≤ x
      · simp only [Pi.mul_apply, exponentialPDF_of_nonneg hx, one_mul]
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,
          ← ENNReal.ofReal_mul (by positivity : 0 ≤ 1 / (1 + k)), ← Real.exp_add]
        congr 1
        rw [← mul_assoc, div_mul_cancel₀ _ hk'.ne', one_mul]
        congr 1
        ring
      · simp [exponentialPDF_of_neg (lt_of_not_ge hx)]
    _ = _ := by
      rw [lintegral_const_mul _ (by unfold exponentialPDF; fun_prop),
        lintegral_exponentialPDF_eq_one hk', mul_one]

private theorem energy_fraction_tail {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1) :
    ((expMeasure 1).prod (expMeasure 1)) {p : ℝ × ℝ | t < p.2 / (p.1 + p.2)} =
      ENNReal.ofReal (1-t) := by
  let k := t / (1-t)
  have hsub : 0 < 1 - t := by linarith
  have hk : 0 ≤ k := div_nonneg ht hsub.le
  rw [Measure.prod_apply (by apply measurableSet_lt <;> fun_prop)]
  calc
    _ = ∫⁻ x, ENNReal.ofReal (Real.exp (-(k*x))) ∂expMeasure 1 := by
      apply lintegral_congr_ae
      filter_upwards [exp_one_ae_pos] with x hx
      rw [← exp_one_Ioi (mul_nonneg hk hx.le)]
      apply measure_congr
      filter_upwards [exp_one_ae_pos] with y hy
      apply propext
      change (t < y / (x+y)) ↔ k*x < y
      rw [lt_div_iff₀ (by positivity)]
      dsimp [k]
      rw [div_mul_eq_mul_div, div_lt_iff₀ hsub]
      constructor <;> intro h <;> linarith
    _ = _ := by
      rw [exponential_laplace hk]
      congr 1
      dsimp [k]
      field_simp
      ring

/-- The energy fraction of the second of two independent, identically distributed
unit exponential variables has the uniform law on the unit interval. -/
theorem exponential_ratio_law :
    ((expMeasure 1).prod (expMeasure 1)).map (fun p : ℝ × ℝ => p.2 / (p.1 + p.2)) =
      unitIntervalLaw := by
  let ν := (expMeasure 1).prod (expMeasure 1)
  let f := fun p : ℝ × ℝ => p.2 / (p.1+p.2)
  have hf : Measurable f := by dsimp [f]; fun_prop
  have hsupport : ∀ᵐ p ∂ν, f p ∈ Icc 0 1 := by
    apply (Measure.ae_prod_iff_ae_ae (by dsimp [f]; measurability)).mpr
    filter_upwards [exp_one_ae_pos] with x hx
    filter_upwards [exp_one_ae_pos] with y hy
    exact ⟨div_nonneg hy.le (add_pos hx hy).le, (div_le_one (add_pos hx hy)).mpr (by linarith)⟩
  change ν.map f = _
  apply Measure.ext_of_Iic
  intro t
  rw [Measure.map_apply hf measurableSet_Iic, unitIntervalLaw, Measure.restrict_apply measurableSet_Iic]
  have hset : Iic t ∩ Icc 0 1 = Icc 0 (min t 1) := by ext; simp; aesop
  rw [hset, Real.volume_Icc, sub_zero]
  by_cases hneg : t < 0
  · rw [min_eq_left (by linarith), ENNReal.ofReal_of_nonpos hneg.le]
    apply measure_mono_null (t := {p | f p ∉ Icc 0 1})
    · intro p hp h
      exact (not_lt_of_ge h.1) (lt_of_le_of_lt hp hneg)
    · exact (ae_iff.mp hsupport)
  by_cases ht : 1 ≤ t
  · rw [min_eq_right ht, ENNReal.ofReal_one]
    apply measure_congr (t := Set.univ) ?_ |>.trans measure_univ
    filter_upwards [hsupport] with p hp
    exact propext (iff_of_true (hp.2.trans ht) (Set.mem_univ p))
  · have ht' := lt_of_not_ge ht
    rw [min_eq_left ht'.le]
    have hc : f ⁻¹' Iic t = {p : ℝ × ℝ | t < f p}ᶜ := by ext; simp
    rw [hc, prob_compl_eq_one_sub (measurableSet_lt measurable_const hf),
      energy_fraction_tail (le_of_not_gt hneg) ht', ENNReal.ofReal_sub _ (le_of_not_gt hneg),
      ENNReal.ofReal_one]
    exact ENNReal.sub_sub_cancel (by simp) (by simpa using ENNReal.ofReal_le_ofReal ht'.le)

end PhaseLinking
