import PhaseLinking.OverlapMean
import Mathlib.Analysis.Real.Pi.Wallis

/-! The Wallis product controls the rate at which the mean normalized overlap decays. -/

namespace PhaseLinking

open Filter
open scoped Topology

private theorem wallis_eq_sq_overlap (k : ℕ) :
    Real.Wallis.W k = (2 * (k : ℝ) + 1) * (overlapMean k)^2 := by
  induction k with
  | zero => simp [Real.Wallis.W]
  | succ k ih =>
    rw [Real.Wallis.W_succ, overlapMean_succ, ih, Nat.cast_succ]
    have h₁ : 0 < 2 * (k : ℝ) + 1 := by positivity
    have h₃ : 0 < 2 * (k : ℝ) + 3 := by positivity
    field_simp
    ring

/-- Bounds on the squared mean overlap in complex dimension `k+1`. -/
theorem overlapMean_sq_bounds (k : ℕ) :
    Real.pi / (4 * ((k : ℝ) + 1)) ≤ (overlapMean k)^2 ∧
    (overlapMean k)^2 ≤ Real.pi / (4 * k + 2) := by
  have hlo := Real.Wallis.le_W k
  have hhi := Real.Wallis.W_le k
  rw [wallis_eq_sq_overlap] at hlo hhi
  have h₁ : 0 < 2 * (k : ℝ) + 1 := by positivity
  have h₂ : 0 < 2 * (k : ℝ) + 2 := by positivity
  constructor
  · rw [div_mul_eq_mul_div, div_le_iff₀ h₂] at hlo
    apply (div_le_iff₀ (by positivity)).mpr
    apply le_of_mul_le_mul_left (a := 2 * (k : ℝ) + 1) _ h₁
    linarith only [hlo]
  · apply (le_div_iff₀ (by positivity)).mpr
    linarith only [hhi]

/-- The leading constant in the probability gap at `k+1` samples. -/
theorem tendsto_scaled_half_overlap :
    Tendsto (fun k : ℕ => Real.sqrt ((k : ℝ) + 1) * (overlapMean k / 2)) atTop
      (𝓝 (Real.sqrt Real.pi / 4)) := by
  have hden : Tendsto (fun k : ℕ => 4 * (k : ℝ) + 2) atTop atTop :=
    Tendsto.atTop_add (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 4))
      tendsto_const_nhds
  have hfrac : Tendsto (fun k : ℕ => (1 : ℝ)/2 + 1/(4*(k : ℝ)+2)) atTop (𝓝 (1/2)) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ)/2)).add
      ((tendsto_const_nhds (x := (1:ℝ))).div_atTop hden)
  have hsq : Tendsto (fun k : ℕ => ((k : ℝ)+1) * (overlapMean k)^2) atTop (𝓝 (Real.pi / 4)) := by
    convert Real.Wallis.tendsto_W_nhds_pi_div_two.mul hfrac using 1
    · funext k
      rw [wallis_eq_sq_overlap]
      have hk : 0 < 4*(k : ℝ)+2 := by positivity
      field_simp
      ring
    · ring
  have hroot := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
  have hhalf := hroot.div_const 2
  convert hhalf using 1
  · funext k
    simp [Real.sqrt_mul (by positivity : 0 ≤ (k : ℝ)+1),
      Real.sqrt_sq (overlapMean_pos k).le, mul_div_assoc]
  · rw [Real.sqrt_div Real.pi_pos.le]
    norm_num
    ring

end PhaseLinking
