import HPLMassRadial

/-! The scaled regularized mass converges against every compactly supported
continuous test function, with total mass fixed by polar integration. -/
noncomputable section
namespace OMA.HodgeLelong
open MeasureTheory Filter Set Metric Complex
open scoped Topology ContDiff


theorem regularMass_scale {t : ℝ} (ht : 0 < t) (z : ℂ) :
    t^2 * regularMass t (t • z) = regularMass 1 z := by
  simp only [regularMass,norm_smul,Real.norm_eq_abs,abs_of_pos ht,one_pow]
  rw [show t ^ 2 + (t * ‖z‖) ^ 2 = t ^ 2 * (1 + ‖z‖ ^ 2) by ring]
  field_simp

theorem regularMass_subst {t : ℝ} (ht : 0 < t) (f : ℂ → ℂ) :
    (∫ z : ℂ, (regularMass t z : ℂ) * f z) =
      ∫ z : ℂ, (regularMass 1 z : ℂ) * f (t • z) := by
  calc
    _ = (t ^ 2) • (∫ z : ℂ, (regularMass t (t • z) : ℂ) * f (t • z)) := by
      rw [Measure.integral_comp_smul_of_nonneg volume
        (fun z : ℂ => (regularMass t z : ℂ) * f z) t (hR := ht.le),
        Complex.finrank_real_complex,smul_inv_smul₀ (pow_ne_zero _ ht.ne')]
    _ = _ := by
      rw [← integral_smul]
      apply integral_congr_ae
      filter_upwards with z
      rw [Complex.real_smul,← mul_assoc,← Complex.ofReal_mul,regularMass_scale ht z]

theorem regularMass_tendsto {f : ℂ → ℂ} (hf : Continuous f) (hc : HasCompactSupport f) :
    Tendsto (fun t : ℝ => ∫ z : ℂ, (regularMass t z : ℂ) * f z)
      (𝓝[>] 0) (𝓝 ((2 * Real.pi : ℂ) * f 0)) := by
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuous hf
  have cont : Continuous (regularMass 1) :=
    continuous_const.div (by fun_prop) (fun z => by positivity)
  have lim : Tendsto (fun t : ℝ => ∫ z : ℂ, (regularMass 1 z : ℂ) * f (t • z))
      (𝓝[>] 0) (𝓝 (∫ z : ℂ, (regularMass 1 z : ℂ) * f 0)) := by
    apply tendsto_integral_filter_of_dominated_convergence
      (fun z : ℂ => ‖regularMass 1 z‖ * C)
    · filter_upwards with t
      exact ((Complex.continuous_ofReal.comp cont).mul
        (hf.comp ((continuous_const (y := t)).smul continuous_id))).aestronglyMeasurable
    · filter_upwards with t
      filter_upwards with z
      rw [norm_mul,Complex.norm_real]
      exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)
    · exact regularMass_one.1.norm.mul_const C
    · filter_upwards with z
      have ct : Continuous (fun t : ℝ => (regularMass 1 z : ℂ) * f (t • z)) := by fun_prop
      simpa only [zero_smul] using
        ((ct.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ))))
  rw [integral_mul_const,integral_complex_ofReal,regularMass_one.2] at lim
  push_cast at lim
  refine lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (regularMass_subst ht f).symm


end OMA.HodgeLelong
