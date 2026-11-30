import PhaseLinking.StarSampling
import PhaseLinking.ConditionalThreshold

/-! Exact probability that a unit-weight triangle of raw Gaussian observations
achieves the closure-phase threshold. -/

namespace PhaseLinking

open MeasureTheory ProbabilityTheory Set
noncomputable section

/-- The closure cosine decides the threshold for the three-edge optimum, including
the specified phase convention on zero Gram entries. -/
theorem optimized_triangle_threshold_iff {m : ℕ} (s : Observations 3 m) :
    3 * Real.sqrt 3 / 2 ≤ optimizedScore (fun _ => 1) s ↔
      0 ≤ triangleCosine s 0 1 2 := by
  let φ := trianglePhases (gram s 0 1) (gram s 1 2) (gram s 2 0)
  let δ := closurePhase φ
  have hopt : optimizedScore (fun _ => 1) s = 3 * Real.cos (δ/3) := by
    rw [optimizedScore_triangle_eq]
    simpa only [Nat.cast_ofNat] using (cycleScore_isGreatest (by decide : 2 ≤ 3) φ).csSup_eq
  have hδ : |δ| ≤ Real.pi := Real.Angle.abs_toReal_le_pi _
  have hcos : Real.cos δ = triangleCosine s 0 1 2 := by
    simp only [δ, φ, closurePhase, Real.Angle.cos_toReal, Real.Angle.cos_coe, Fin.sum_univ_three]
    rfl
  have hc : Real.cos (δ / 3) = Real.cos (|δ| / 3) := by
    rw [← Real.cos_abs (δ / 3)]
    simp [abs_div]
  rw [hopt, ← hcos, hc, ← Real.cos_abs δ]
  have h1 : |δ| / 3 ∈ Icc 0 Real.pi := ⟨by positivity, by linarith [Real.pi_pos]⟩
  have h2 : Real.pi / 6 ∈ Icc 0 Real.pi := by constructor <;> linarith [Real.pi_pos]
  have h3 : Real.pi / 2 ∈ Icc 0 Real.pi := by constructor <;> linarith [Real.pi_pos]
  calc
    _ ↔ Real.cos (Real.pi / 6) ≤ Real.cos (|δ| / 3) := by
      rw [Real.cos_pi_div_six]
      constructor <;> intro h <;> linarith
    _ ↔ |δ| / 3 ≤ Real.pi / 6 := Real.strictAntiOn_cos.le_iff_ge h2 h1
    _ ↔ |δ| ≤ Real.pi / 2 := by constructor <;> intro h <;> linarith
    _ ↔ _ := by
      simpa only [Real.cos_pi_div_two] using
        (Real.strictAntiOn_cos.le_iff_ge h3 ⟨abs_nonneg _, hδ⟩).symm

/-- For three unit-weight channels with a positive number of independent
Gaussian samples each, the probability of reaching the threshold is one half
plus one half the mean normalized overlap of two sample rows. -/
theorem gaussian_triangle_threshold_probability (n : ℕ) :
    (noiseLaw 3 (n+1)) {s | 3 * Real.sqrt 3 / 2 ≤ optimizedScore (fun _ => 1) s} =
      ENNReal.ofReal ((1 + overlapMean n) / 2) := by
  let μ := stdGaussian (SampleRow (n+1))
  let H := {p : SampleRow (n+1) × SampleRow (n+1) × SampleRow (n+1) |
    0 ≤ rowTriangleCos p.1 p.2.1 p.2.2}
  have hH : MeasurableSet H := by
    apply measurableSet_le measurable_const
    unfold rowTriangleCos
    fun_prop
  have heq : (noiseLaw 3 (n+1)) {s | 3 * Real.sqrt 3 / 2 ≤ optimizedScore (fun _ => 1) s} =
      (μ.prod (μ.prod μ)) H := by
    rw [← (rawThreeRows_preserves (n+1)).measure_preimage hH.nullMeasurableSet]
    apply congrArg
    ext s
    exact (optimized_triangle_threshold_iff s).trans (by rw [← raw_rowTriangleCos]; rfl)
  rw [heq, Measure.prod_apply hH]
  calc
    _ = ∫⁻ _ : SampleRow (n+1), ENNReal.ofReal ((1 + overlapMean n)/2) ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [gaussian_row_ae_ne_zero n] with x hx
      have hs : MeasurableSet (Prod.mk x ⁻¹' H) := hH.preimage (by fun_prop)
      rw [Measure.prod_apply hs]
      let r := fun y : SampleRow (n+1) => ‖inner ℂ x y‖ / (‖x‖ * ‖y‖)
      have hr : Integrable r μ := normalized_inner_integrable x
      calc
        _ = ∫⁻ y, ENNReal.ofReal ((1+r y)/2) ∂μ := by
          apply lintegral_congr_ae
          filter_upwards [inner_row_ae_ne_zero hx] with y hy
          exact conditional_triangle_threshold x y hy
        _ = ENNReal.ofReal (∫ y, (1 + r y)/2 ∂μ) := by
          apply (ofReal_integral_eq_lintegral_ofReal (((integrable_const _).add hr).div_const 2) _).symm
          exact ae_of_all _ fun y => by dsimp [r]; positivity
        _ = _ := by
          rw [integral_div, integral_add (integrable_const _) hr, integral_const]
          simp [μ, r, expected_normalized_overlap n hx]
    _ = _ := by simp [μ]

end
end PhaseLinking
