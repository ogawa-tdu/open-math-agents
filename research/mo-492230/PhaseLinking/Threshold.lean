import Mathlib

/-! The finite-sample triangle threshold in independent uniform energy coordinates. -/

namespace PhaseLinking

open MeasureTheory Set
open scoped ENNReal Interval

/-- Lebesgue measure on the unit interval, of total mass one. -/
noncomputable def unitIntervalLaw : Measure ℝ := volume.restrict (Icc 0 1)

instance : IsProbabilityMeasure unitIntervalLaw where
  measure_univ := by simp [unitIntervalLaw, Real.volume_Icc]

/-- For fixed overlap `r`, the favored eigendirection of the third channel needs
at least the fraction `(1-r)/2` of its energy. We use the energy fraction in
the opposite eigendirection for the uniformly distributed second coordinate. -/
def twoLookHighEvent : Set (ℝ × ℝ) :=
  {p | 2 * p.2 ≤ 1 + Real.sqrt p.1}

/-- Closure product when the first two unit vectors have real coordinates
`(c,s)` and `(c,-s)`, with real overlap `r`, and the third is `(z,w)`. -/
def symmetricClosure (r c s : ℝ) (z w : ℂ) : ℂ :=
  r * (c * star z - s * star w) * (c * z + s * w)

theorem re_symmetricClosure (r c s : ℝ) (z w : ℂ) :
    (symmetricClosure r c s z w).re =
      r * (c ^ 2 * Complex.normSq z - s ^ 2 * Complex.normSq w) := by
  simp [symmetricClosure, Complex.mul_re, Complex.mul_im, Complex.normSq_apply]
  ring

/-- In the symmetric basis the sign of the real closure product is decided
by the energy fraction in the second component of the third channel. -/
theorem re_symmetricClosure_nonneg_iff {r c s : ℝ} {z w : ℂ}
    (hr : 0 < r) (hc : c ^ 2 = (1 + r) / 2) (hs : s ^ 2 = (1 - r) / 2)
    (hz : 0 < Complex.normSq z + Complex.normSq w) :
    0 ≤ (symmetricClosure r c s z w).re ↔
      (r ^ 2, Complex.normSq w / (Complex.normSq z + Complex.normSq w)) ∈ twoLookHighEvent := by
  rw [re_symmetricClosure, mul_nonneg_iff_of_pos_left hr, hc, hs]
  change _ ↔ 2 * (Complex.normSq w / (Complex.normSq z + Complex.normSq w)) ≤
    1 + Real.sqrt (r ^ 2)
  rw [Real.sqrt_sq hr.le, ← mul_div_assoc, div_le_iff₀ hz]
  constructor <;> intro h <;> linarith

private theorem measurableSet_highEvent : MeasurableSet twoLookHighEvent := by
  apply measurableSet_le <;> fun_prop

theorem uniform_high_slice (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
    unitIntervalLaw (Prod.mk u ⁻¹' twoLookHighEvent) = ENNReal.ofReal ((1 + Real.sqrt u) / 2) := by
  let t := (1 + Real.sqrt u) / 2
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have ht' : t ≤ 1 := by
    have hs := Real.sqrt_le_sqrt hu.2
    rw [Real.sqrt_one] at hs
    dsimp [t]
    linarith
  have hmeas : MeasurableSet (Prod.mk u ⁻¹' twoLookHighEvent) :=
    measurableSet_highEvent.preimage (by fun_prop)
  rw [unitIntervalLaw, Measure.restrict_apply hmeas]
  have hset : (Prod.mk u ⁻¹' twoLookHighEvent) ∩ Icc 0 1 = Icc 0 t := by
    ext v
    change (2 * v ≤ 1 + Real.sqrt u ∧ 0 ≤ v ∧ v ≤ 1) ↔ 0 ≤ v ∧ v ≤ t
    dsimp [t] at *
    constructor <;> rintro ⟨h₁, h₂⟩
    · exact ⟨h₂.1, by linarith⟩
    · exact ⟨by linarith, h₁, le_trans h₂ ht'⟩
  rw [hset, Real.volume_Icc, sub_zero]

theorem integral_mean_overlap :
    ∫ u in (0 : ℝ)..1, (1 + Real.sqrt u) / 2 = 5 / 6 := by
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add
    (intervalIntegrable_const) (Real.continuous_sqrt.intervalIntegrable ..)]
  have hs : ∫ u in (0 : ℝ)..1, Real.sqrt u = 2 / 3 := by
    simp_rw [Real.sqrt_eq_rpow]
    rw [integral_rpow (Or.inl (by norm_num))]
    norm_num
  rw [hs]
  norm_num

/-- For independent unit-uniform squared overlap and rotated energy fraction,
the probability of exceeding the half-plane threshold is exactly five sixths. -/
theorem twoLook_uniform_probability :
    (unitIntervalLaw.prod unitIntervalLaw) twoLookHighEvent = ENNReal.ofReal (5 / 6) := by
  let f := fun u : ℝ => (1 + Real.sqrt u) / 2
  have hf : Continuous f := by dsimp [f]; fun_prop
  rw [Measure.prod_apply measurableSet_highEvent]
  calc
    _ = ∫⁻ u, ENNReal.ofReal (f u) ∂unitIntervalLaw := by
      apply lintegral_congr_ae
      apply (ae_restrict_iff' measurableSet_Icc).2
      exact ae_of_all _ uniform_high_slice
    _ = ENNReal.ofReal (∫ u in Icc (0 : ℝ) 1, f u) := by
      apply Eq.symm
      apply ofReal_integral_eq_lintegral_ofReal (hf.integrableOn_Icc)
      exact ae_of_all _ (fun u => by dsimp [f]; positivity)
    _ = _ := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      rw [show (∫ u in (0 : ℝ)..1, f u) = 5 / 6 from integral_mean_overlap]

end PhaseLinking
