import PhaseLinking.OverlapMean

/-! The exact high-score probability as the number of independent samples varies. -/

namespace PhaseLinking

open Filter
open scoped Topology

noncomputable section

/-- Probability of reaching the triangle threshold with `k + 1` samples per channel. -/
def triangleThresholdProbability (k : ℕ) : ℝ := (1 + overlapMean k) / 2

@[simp] theorem triangleThresholdProbability_one_sample :
    triangleThresholdProbability 0 = 1 := by norm_num [triangleThresholdProbability]

@[simp] theorem triangleThresholdProbability_two_samples :
    triangleThresholdProbability 1 = 5/6 := by norm_num [triangleThresholdProbability]

@[simp] theorem triangleThresholdProbability_three_samples :
    triangleThresholdProbability 2 = 23/30 := by
  norm_num [triangleThresholdProbability, show (2 : ℕ) = 1+1 by decide, overlapMean_succ]

theorem triangleThresholdProbability_strictAnti : StrictAnti triangleThresholdProbability := by
  apply strictAnti_nat_of_succ_lt
  intro k
  have hr : (2*(k:ℝ)+2) / (2*k+3) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have h := mul_lt_mul_of_pos_right hr (overlapMean_pos k)
  rw [triangleThresholdProbability, triangleThresholdProbability, overlapMean_succ]
  linarith

/-- The overlap in factorial form, suitable for exact comparisons at finite sample sizes. -/
theorem overlapMean_eq_factorial (k : ℕ) :
    overlapMean k = ((4^k * k.factorial^2 : ℕ) : ℝ) / (2*k+1).factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [overlapMean_succ, ih, show 2*k.succ + 1 = (2*k+1+1)+1 by omega,
      Nat.factorial_succ (2*k+1+1), Nat.factorial_succ (2*k+1),
      Nat.factorial_succ k, pow_succ (4 : ℕ)]
    push_cast
    field_simp
    ring

/-- With `k + 1` samples, the exact high-score probability first drops to 55% or below
at 79 samples. -/
theorem triangleThresholdProbability_le_eleven_twentieths_iff (k : ℕ) :
    triangleThresholdProbability k ≤ 11/20 ↔ 78 ≤ k := by
  have hc (n : ℕ) : triangleThresholdProbability n ≤ 11/20 ↔
      10 * (4^n * n.factorial^2) ≤ (2*n+1).factorial := by
    have h (x : ℝ) : (1+x)/2 ≤ 11/20 ↔ x ≤ 1/10 := by constructor <;> intro hx <;> linarith
    rw [triangleThresholdProbability, h, overlapMean_eq_factorial,
      div_le_div_iff₀ (by positivity) (by norm_num), one_mul, mul_comm]
    exact_mod_cast Iff.rfl
  constructor
  · intro hk
    by_contra! hsmall
    have h77 := (triangleThresholdProbability_strictAnti.antitone (show k ≤ 77 by omega)).trans hk
    exact (show ¬ triangleThresholdProbability 77 ≤ 11/20 by rw [hc]; decide) h77
  · intro hk
    exact (triangleThresholdProbability_strictAnti.antitone hk).trans (by rw [hc]; decide)

/-- A finite-sample upper bound for the squared overlap, obtained from its recurrence. -/
theorem overlapMean_sq_le (k : ℕ) : overlapMean k ^ 2 ≤ 1 / ((k:ℝ) + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [overlapMean_succ, mul_pow, Nat.cast_succ]
    apply (mul_le_mul_of_nonneg_left ih (sq_nonneg _)).trans
    field_simp
    nlinarith [Nat.cast_nonneg (α := ℝ) k]

theorem overlapMean_tendsto : Tendsto overlapMean atTop (𝓝 0) := by
  have h : Tendsto (fun k : ℕ => overlapMean k ^ 2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun _ => sq_nonneg _) overlapMean_sq_le
  simpa [Real.sqrt_sq (overlapMean_pos _).le] using h.sqrt

theorem triangleThresholdProbability_tendsto :
    Tendsto triangleThresholdProbability atTop (𝓝 (1/2)) := by
  change Tendsto (fun k => (1 + overlapMean k) / 2) atTop (𝓝 (1/2))
  simpa only [add_zero] using
    ((tendsto_const_nhds (x := 1)).add overlapMean_tendsto).div_const 2

end
end PhaseLinking
