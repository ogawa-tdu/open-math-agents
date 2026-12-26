import HPLMassRadial
import HPLMassDeriv

/-! The regularization tends to the locally integrable logarithm. -/
noncomputable section
namespace OMA.HodgeLelong
open MeasureTheory Filter Set Metric Complex
open scoped Topology ContDiff


theorem log_mul_integrable {f : ℂ → ℂ} (hf : Continuous f) (hc : HasCompactSupport f) :
    Integrable (fun z : ℂ => (Real.log ‖z‖ : ℂ) * f z) := by
  obtain ⟨r,hr⟩ := hc.isCompact.isBounded.subset_closedBall (0 : ℂ)
  have hs : tsupport f ⊆ ball (0 : ℂ) (|r| + 1) :=
    hr.trans (closedBall_subset_ball (by linarith [le_abs_self r]))
  have h : IntegrableOn (fun z : ℂ => (Real.log ‖z‖ : ℂ)) (tsupport f) :=
    (Integrable.ofReal ((log_norm_on (R := |r|+1) (by positivity)).mono_set hs))
  refine (integrableOn_iff_integrable_of_support_subset ?_).mp
    (h.mul_continuousOn hf.continuousOn hc.isCompact)
  intro z hz
  apply subset_tsupport f
  intro h0
  apply hz
  simp [h0]

theorem softLog_zero (z : ℂ) : softLog 0 z = Real.log ‖z‖ := by
  simp [softLog,den,Real.log_pow]

theorem softLog_bound {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) {z : ℂ} (hz : z ≠ 0) :
    |softLog t z| ≤ |Real.log ‖z‖| + |softLog 1 z| := by
  have a : softLog 0 z ≤ softLog t z := by
    unfold softLog den
    gcongr
  have b : softLog t z ≤ softLog 1 z := by
    unfold softLog den
    gcongr
  rw [softLog_zero] at a
  exact abs_le.mpr ⟨by linarith [neg_le_abs (Real.log ‖z‖),abs_nonneg (softLog 1 z)],
    by linarith [le_abs_self (softLog 1 z),abs_nonneg (Real.log ‖z‖)]⟩

theorem softLog_tendsto {f : ℂ → ℂ} (hf : Continuous f) (hc : HasCompactSupport f) :
    Tendsto (fun t : ℝ => ∫ z : ℂ, (softLog t z : ℂ) * f z)
      (𝓝[>] 0) (𝓝 (∫ z : ℂ, (Real.log ‖z‖ : ℂ) * f z)) := by
  have cont {t : ℝ} (ht : 0 < t) : Continuous (fun z : ℂ => (softLog t z : ℂ) * f z) :=
    (Complex.continuous_ofReal.comp (softLog_smooth ht).continuous).mul hf
  apply tendsto_integral_filter_of_dominated_convergence
    (fun z : ℂ => ‖(Real.log ‖z‖ : ℂ) * f z‖ + ‖(softLog 1 z : ℂ) * f z‖)
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact (cont ht).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with t ht ht'
    filter_upwards [volume.ae_ne (0:ℂ)] with z hz
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,← add_mul]
    exact mul_le_mul_of_nonneg_right (softLog_bound ht (le_of_lt ht') hz) (norm_nonneg _)
  · exact (log_mul_integrable hf hc).norm.add
      ((cont one_pos).integrable_of_hasCompactSupport hc.mul_left).norm
  · filter_upwards [volume.ae_ne (0 : ℂ)] with z hz
    have c : ContinuousAt (fun t : ℝ => (softLog t z : ℂ) * f z) 0 := by
      unfold softLog den
      fun_prop (disch := positivity)
    simpa only [softLog_zero] using
      (c.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ))))


end OMA.HodgeLelong
