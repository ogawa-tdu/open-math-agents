import PhaseLinking.OverlapQuantileDef
import PhaseLinking.OverlapMean
import PhaseLinking.ProjectedPair
import PhaseLinking.Calibration

/-! Realize the normalized overlap at every sample size using a common uniform variable. -/

namespace PhaseLinking

open MeasureTheory ProbabilityTheory Set
noncomputable section

private theorem quantile_tail (k : ℕ) {t : ℝ} (ht : 0 ≤ t) (ht1 : t < 1) :
    unitIntervalLaw {u | t < overlapQuantile k u} = ENNReal.ofReal ((1-t^2)^(k+1)) := by
  let a := (1-t^2)^(k+1)
  have hbase : 0 ≤ 1-t^2 := by nlinarith
  have ha1 : a ≤ 1 := pow_le_one₀ hbase (by nlinarith)
  have hs : {u | t < overlapQuantile k u} ∩ Icc 0 1 = Ico 0 a := by
    ext u
    change (t < Real.sqrt (1-u^((k:ℝ)+1)⁻¹) ∧ 0 ≤ u ∧ u ≤ 1) ↔ 0 ≤ u ∧ u < a
    have hi (hu : 0 ≤ u) : t < Real.sqrt (1-u^((k:ℝ)+1)⁻¹) ↔ u < a := by
      rw [Real.lt_sqrt ht]
      have h := Real.rpow_inv_lt_iff_of_pos (z := (k:ℝ)+1) hu hbase (by positivity)
      rw [← Nat.cast_succ, Real.rpow_natCast] at h
      change _ ↔ u < (1-t^2)^(k+1)
      -- Restore the real exponent on the left of the equivalence.
      push_cast at h
      exact (show t^2 < 1-u^((k:ℝ)+1)⁻¹ ↔ u^((k:ℝ)+1)⁻¹ < 1-t^2 by constructor <;> intro h <;> linarith).trans h
    constructor
    · rintro ⟨hs, hu, _⟩
      exact ⟨hu, (hi hu).mp hs⟩
    · rintro ⟨hu, hlt⟩
      exact ⟨(hi hu).mpr hlt, hu, hlt.le.trans ha1⟩
  rw [unitIntervalLaw, Measure.restrict_apply (measurableSet_lt measurable_const (by unfold overlapQuantile; fun_prop)),
    hs, Real.volume_Ico, sub_zero]

theorem overlap_quantile_law (k : ℕ) {x : SampleRow (k+2)} (hx : x ≠ 0) :
    (stdGaussian (SampleRow (k+2))).map (fun y => ‖inner ℂ x y‖/(‖x‖*‖y‖)) =
      unitIntervalLaw.map (overlapQuantile k) := by
  let f := fun y : SampleRow (k+2) => ‖inner ℂ x y‖/(‖x‖*‖y‖)
  let μ := stdGaussian (SampleRow (k+2))
  have hf : Measurable f := by dsimp [f]; fun_prop
  have hq : Measurable (overlapQuantile k) := by unfold overlapQuantile; fun_prop
  have hfn (y) : 0 ≤ f y := by dsimp [f]; positivity
  have hfb (y) : f y ≤ 1 := by
    by_cases h : y = 0
    · simp [h,f]
    · exact (div_le_one (mul_pos (norm_pos_iff.mpr hx) (norm_pos_iff.mpr h))).mpr (norm_inner_le_norm x y)
  have hqb : ∀ᵐ u ∂unitIntervalLaw, overlapQuantile k u ≤ 1 := by
    filter_upwards [uniform_ae_interior] with u hu
    have hp : 0 ≤ u ^ ((k:ℝ)+1)⁻¹ := Real.rpow_nonneg hu.1.le _
    unfold overlapQuantile
    exact (Real.sqrt_le_iff).mpr ⟨by norm_num, by linarith⟩
  change μ.map f = _
  let := Measure.isProbabilityMeasure_map (μ := μ) hf.aemeasurable
  let := Measure.isProbabilityMeasure_map (μ := unitIntervalLaw) hq.aemeasurable
  apply Measure.ext_of_Iic
  intro t
  rw [← compl_Ioi, prob_compl_eq_one_sub measurableSet_Ioi, prob_compl_eq_one_sub measurableSet_Ioi]
  congr 1
  rw [Measure.map_apply hf measurableSet_Ioi, Measure.map_apply hq measurableSet_Ioi]
  by_cases ht : t < 0
  · have hl : f ⁻¹' Ioi t = univ := Set.eq_univ_of_forall fun y => ht.trans_le (hfn y)
    have hr : overlapQuantile k ⁻¹' Ioi t = univ := Set.eq_univ_of_forall fun u => ht.trans_le (Real.sqrt_nonneg _)
    rw [hl, hr, measure_univ, measure_univ]
  by_cases ht1 : 1 ≤ t
  · have hl : f ⁻¹' Ioi t = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun y => not_lt_of_ge ((hfb y).trans ht1)
    rw [hl, measure_empty]
    symm
    simpa only [preimage_ofPred_eq, Ioi, not_not] using
      (ae_iff.mp (hqb.mono fun u hu => not_lt_of_ge (hu.trans ht1)))
  let v := ((‖x‖ : ℂ)⁻¹) • x
  have hv : ‖v‖ = 1 := by simp [v, norm_smul, hx]
  have hs : f ⁻¹' Ioi t = {y | t^2 < ‖inner ℂ v y‖^2/‖y‖^2} := by
    ext y
    have h : f y ^ 2 = ‖inner ℂ v y‖^2/‖y‖^2 := by
      simp [v, f, mul_pow, div_eq_mul_inv]
      ring
    change t < f y ↔ t^2 < ‖inner ℂ v y‖^2/‖y‖^2
    rw [← h, sq_lt_sq₀ (le_of_not_gt ht) (hfn y)]
  rw [hs, gaussian_unit_projection_tail hv (sq_nonneg _) (by nlinarith [lt_of_not_ge ht1, le_of_not_gt ht])]
  exact (quantile_tail k (le_of_not_gt ht) (lt_of_not_ge ht1)).symm

theorem overlap_ae_mem_Ioo (k : ℕ) {x : SampleRow (k+2)} (hx : x ≠ 0) :
    ∀ᵐ y ∂stdGaussian (SampleRow (k+2)), ‖inner ℂ x y‖ / (‖x‖ * ‖y‖) ∈ Ioo 0 1 := by
  let f := fun y : SampleRow (k+2) => ‖inner ℂ x y‖/(‖x‖*‖y‖)
  have hf : Measurable f := by dsimp [f]; fun_prop
  have hq : Measurable (overlapQuantile k) := by unfold overlapQuantile; fun_prop
  have h : ∀ᵐ r ∂unitIntervalLaw.map (overlapQuantile k), r ∈ Ioo 0 1 :=
    (ae_map_iff hq.aemeasurable measurableSet_Ioo).mpr
      (uniform_ae_interior.mono fun _ hu => overlapQuantile_mem_Ioo k hu)
  rw [← overlap_quantile_law k hx] at h
  exact (ae_map_iff hf.aemeasurable measurableSet_Ioo).mp h

end
end PhaseLinking
