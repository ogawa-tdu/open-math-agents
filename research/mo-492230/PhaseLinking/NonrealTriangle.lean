import PhaseLinking.TriangleScoreLaw
import PhaseLinking.CoupledScore

/-! An oriented Gaussian triangle almost surely has nonreal Gram product from two samples on. -/

namespace PhaseLinking

open MeasureTheory ProbabilityTheory Set
noncomputable section

private theorem ae_raw_triangle_edges_ne_zero (k : ℕ) :
    ∀ᵐ z ∂noiseLaw 3 (k+1), gram z 0 1 ≠ 0 ∧ gram z 1 2 ≠ 0 ∧ gram z 2 0 ≠ 0 := by
  let μ := stdGaussian (SampleRow (k+1))
  have he : ∀ᵐ p : SampleRow (k+1) × SampleRow (k+1) × SampleRow (k+1) ∂μ.prod (μ.prod μ),
      inner ℂ p.2.1 p.1 ≠ 0 ∧ inner ℂ p.2.2 p.2.1 ≠ 0 ∧ inner ℂ p.1 p.2.2 ≠ 0 := by
    apply (Measure.ae_prod_iff_ae_ae (by measurability)).mpr
    filter_upwards [gaussian_row_ae_ne_zero k] with x hx
    apply (Measure.ae_prod_iff_ae_ae (by measurability)).mpr
    filter_upwards [inner_row_ae_ne_zero hx, gaussian_row_ae_ne_zero k] with y hxy hy
    filter_upwards [inner_row_ae_ne_zero hx, inner_row_ae_ne_zero hy] with z hxz hyz
    refine ⟨fun h => hxy ?_, fun h => hyz ?_, hxz⟩ <;>
      simpa only [inner_conj_symm, map_zero] using congrArg (starRingEnd ℂ) h
  have h := (rawThreeRows_preserves (k+1)).quasiMeasurePreserving.tendsto_ae he
  filter_upwards [h] with z hz
  change inner ℂ (standardizedSampleRow z 1) (standardizedSampleRow z 0) ≠ 0 ∧
    inner ℂ (standardizedSampleRow z 2) (standardizedSampleRow z 1) ≠ 0 ∧
    inner ℂ (standardizedSampleRow z 0) (standardizedSampleRow z 2) ≠ 0 at hz
  simpa only [inner_standardizedSampleRow, ne_eq, mul_eq_zero, OfNat.ofNat_ne_zero, false_or] using hz

private theorem angleScore_ge_half (w : ℂ) : 3 / 2 ≤ angleScore w := by
  have h := Real.strictAntiOn_cos.antitoneOn
    (show |w.arg| / 3 ∈ Icc 0 Real.pi by constructor <;> linarith [abs_nonneg w.arg, Complex.abs_arg_le_pi w, Real.pi_pos])
    (show Real.pi / 3 ∈ Icc 0 Real.pi by constructor <;> linarith [Real.pi_pos])
    (show |w.arg| / 3 ≤ Real.pi / 3 by linarith [Complex.abs_arg_le_pi w])
  rw [Real.cos_pi_div_three] at h
  unfold angleScore
  rw [← Real.cos_abs (w.arg / 3), abs_div, abs_of_pos (by norm_num : (0:ℝ) < 3)]
  linarith

private theorem ae_triangle_score_interior (k : ℕ) :
    ∀ᵐ z ∂noiseLaw 3 (k+2), optimizedScore (fun _ => 1) z ∈ Ioo (3/2) 3 := by
  have h : ∀ᵐ p ∂couplingLaw, coupledScore k p ∈ Ioo (3/2) 3 := by
    filter_upwards [coupling_ae_good] with p hp
    exact ⟨(angleScore_ge_half _).trans_lt (coupledScore_strictAnti p hp.1 hp.2 (Nat.lt_succ_self k)),
      coupledScore_lt_three k p hp.2⟩
  have hm := (ae_map_iff (measurable_coupledScore k).aemeasurable measurableSet_Ioo).mpr h
  rw [← gaussian_triangle_score_law k] at hm
  exact (ae_map_iff (measurable_optimizedScore _).aemeasurable measurableSet_Ioo).mp hm

/-- For three independent Gaussian channels the product of the three cyclic Gram entries
almost surely has nonzero imaginary part whenever there are at least two samples. -/
theorem gaussian_triangle_product_ae_nonreal (k : ℕ) :
    ∀ᵐ z ∂noiseLaw 3 (k+2), (gram z 0 1 * gram z 1 2 * gram z 2 0).im ≠ 0 := by
  filter_upwards [ae_raw_triangle_edges_ne_zero (k+1), ae_triangle_score_interior k] with z hz hs
  rw [optimizedScore_triangle_eq, triangle_optimum hz.1 hz.2.1 hz.2.2] at hs
  let p := gram z 0 1 * gram z 1 2 * gram z 2 0
  change 3 / 2 < 3 * Real.cos (p.arg / 3) ∧ 3 * Real.cos (p.arg / 3) < 3 at hs
  change p.im ≠ 0
  intro h
  by_cases hr : 0 ≤ p.re
  · rw [Complex.arg_eq_zero_iff.mpr ⟨hr,h⟩] at hs
    norm_num at hs
  · rw [Complex.arg_eq_pi_iff.mpr ⟨lt_of_not_ge hr,h⟩, Real.cos_pi_div_three] at hs
    norm_num at hs

end
end PhaseLinking
