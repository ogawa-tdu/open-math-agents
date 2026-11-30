import PhaseLinking.ObservedScore

/-! An expected-score bound from the exact high-score probability. -/

namespace PhaseLinking

open MeasureTheory Set
open scoped ENNReal

private theorem score_formula (x y z : TwoLookRow) :
    twoLookScore x y z = 3 * Real.cos (closurePhase (trianglePhases (twoLookCovariance x y)
      (twoLookCovariance y z) (twoLookCovariance z x)) / 3) := by
  simpa only [twoLookScore, Nat.cast_ofNat] using
    (cycleScore_isGreatest (by decide : 2 ≤ 3)
      (trianglePhases (twoLookCovariance x y) (twoLookCovariance y z)
        (twoLookCovariance z x))).csSup_eq

theorem measurable_twoLookScore : Measurable
    (fun p : TwoLookRow × TwoLookRow × TwoLookRow => twoLookScore p.1 p.2.1 p.2.2) := by
  have hsum (a b c : ℂ) : (∑ i, trianglePhases a b c i) = a.arg + b.arg + c.arg := by
    rw [Fin.sum_univ_three]
    rfl
  simp_rw [score_formula, closurePhase, hsum, Real.Angle.toReal_coe, ← Complex.arg_exp_mul_I]
  unfold twoLookCovariance
  fun_prop

/-- Even the least consistent closure phase on a triangle gives half the
maximum possible score. -/
theorem twoLookScore_bounds (x y z : TwoLookRow) :
    3 / 2 ≤ twoLookScore x y z ∧ twoLookScore x y z ≤ 3 := by
  rw [score_formula]
  let φ := trianglePhases (twoLookCovariance x y) (twoLookCovariance y z) (twoLookCovariance z x)
  change 3 / 2 ≤ 3 * Real.cos (closurePhase φ / 3) ∧ 3 * Real.cos (closurePhase φ / 3) ≤ 3
  have hb : |closurePhase φ| ≤ Real.pi := Real.Angle.abs_toReal_le_pi _
  have hc : 1 / 2 ≤ Real.cos (closurePhase φ / 3) := by
    rw [← Real.cos_abs, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 3),
      ← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
      (by linarith [Real.pi_pos]) (by linarith)
  constructor <;> linarith [Real.cos_le_one (closurePhase φ / 3)]

/-- With two samples and three equally weighted channels, the probability
of exceeding the threshold yields a concrete bound for the expected optimum. -/
theorem twoLook_expectation_lower_bound
    (hp : (twoLookGaussian.prod (twoLookGaussian.prod twoLookGaussian))
      {p | 3 * Real.sqrt 3 / 2 ≤ twoLookScore p.1 p.2.1 p.2.2} = ENNReal.ofReal (5/6)) :
    (1 + 5 * Real.sqrt 3) / 4 ≤ ∫ p, twoLookScore p.1 p.2.1 p.2.2
      ∂(twoLookGaussian.prod (twoLookGaussian.prod twoLookGaussian)) := by
  let μ := twoLookGaussian.prod (twoLookGaussian.prod twoLookGaussian)
  let S := fun p : TwoLookRow × TwoLookRow × TwoLookRow => twoLookScore p.1 p.2.1 p.2.2
  let H := {p | 3 * Real.sqrt 3 / 2 ≤ S p}
  let c := 3 * Real.sqrt 3 / 2 - 3 / 2
  have hm : MeasurableSet H := measurableSet_le measurable_const measurable_twoLookScore
  have hb (p) : 3 / 2 ≤ S p ∧ S p ≤ 3 := twoLookScore_bounds _ _ _
  have hS : Integrable S μ := by
    apply (integrable_const (μ := μ) (3 : ℝ)).mono' measurable_twoLookScore.aestronglyMeasurable
    exact ae_of_all _ fun p => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [(hb p).1] : 0 ≤ S p)]
      exact (hb p).2
  have hi : Integrable (H.indicator (fun _ => c)) μ := (integrable_const c).indicator hm
  have hpoint (p) : 3 / 2 + H.indicator (fun _ => c) p ≤ S p := by
    by_cases h : p ∈ H
    · rw [indicator_of_mem h]
      change 3 * Real.sqrt 3 / 2 ≤ S p at h
      dsimp [c]
      linarith
    · rw [indicator_of_notMem h, add_zero]
      exact (hb p).1
  have h := integral_mono ((integrable_const (3 / 2 : ℝ)).add hi) hS hpoint
  change ∫ p, 3 / 2 + H.indicator (fun _ => c) p ∂μ ≤ _ at h
  have hreal : μ.real H = 5 / 6 := by
    rw [measureReal_def, show μ H = ENNReal.ofReal (5 / 6) from hp]
    norm_num
  rw [integral_add (integrable_const _) hi, integral_const, integral_indicator hm,
    setIntegral_const, hreal] at h
  norm_num [c, smul_eq_mul] at h
  change _ ≤ ∫ p, S p ∂μ
  linarith

end PhaseLinking
