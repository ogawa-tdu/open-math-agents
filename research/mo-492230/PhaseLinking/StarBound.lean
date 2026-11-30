import PhaseLinking.StarSampling

/-! A finite-sample lower bound for optimized phase linking on an arbitrary weighted graph. -/

namespace PhaseLinking

open MeasureTheory
noncomputable section

/-- The guaranteed contribution per unit of weight on an edge away from the chosen hub.
The data model uses a positive number of samples. -/
def starCoefficient : ℕ → ℝ
  | 0 => 0
  | k + 1 => Real.pi / 4 * overlapMean k

theorem starCoefficient_two : starCoefficient 2 = Real.pi / 6 := by
  simp [starCoefficient]
  ring

theorem starCoefficient_succ {m : ℕ} (hm : 0 < m) :
    starCoefficient (m+1) = (2*(m:ℝ))/(2*m+1) * starCoefficient m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  simp only [starCoefficient, overlapMean_succ, Nat.cast_succ]
  ring_nf

/-- For any number of channels, any positive sample size, and any fixed
nonnegative pair weights, the expected optimal score is bounded below by a
weighted degree plus an explicit fraction of the remaining weight. -/
theorem expected_optimizedScore_star_bound {n m : ℕ} [NeZero n] (hm : 0 < m)
    (w : Edge n → ℝ) (hw : ∀ e, 0 ≤ w e) :
    maxWeightedDegree w + starCoefficient m * ((∑ e, w e) - maxWeightedDegree w) ≤
      ∫ z, optimizedScore w z ∂noiseLaw n m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  exact expected_optimizedScore_ge_max_star w hw (triangleMean_ge_overlap k)

/-- Two samples give a coefficient of π/6, independently of the channel count. -/
theorem two_sample_star_bound {n : ℕ} [NeZero n] (w : Edge n → ℝ) (hw : ∀ e, 0 ≤ w e) :
    maxWeightedDegree w + (Real.pi / 6) * ((∑ e, w e) - maxWeightedDegree w) ≤
      ∫ z, optimizedScore w z ∂noiseLaw n 2 := by
  simpa only [starCoefficient_two] using expected_optimizedScore_star_bound (m := 2) (by decide) w hw

end
end PhaseLinking
