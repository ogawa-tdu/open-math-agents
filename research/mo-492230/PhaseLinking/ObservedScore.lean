import PhaseLinking.IsotropicRows
import PhaseLinking.Triangle

/-! The three-edge optimum for the actual two-sample covariance observations. -/

namespace PhaseLinking

open MeasureTheory
open scoped InnerProductSpace ComplexConjugate

/-- Two rows with standard real and imaginary coordinates give standard circular
complex samples after division by `√2`. Averaging their two outer products
contributes the second factor of one half. -/
noncomputable def twoLookCovariance (x y : TwoLookRow) : ℂ :=
  (1 / 4 : ℂ) * inner ℂ y x

theorem twoLookCovariance_eq_sample (x y : TwoLookRow) :
    twoLookCovariance x y = (1 / 2 : ℂ) * ∑ k : Fin 2,
      (x k / (Real.sqrt 2 : ℂ)) * conj (y k / (Real.sqrt 2 : ℂ)) := by
  have hs : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hn : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 2)).ne'
  simp only [twoLookCovariance, PiLp.inner_apply, RCLike.inner_apply, Fin.sum_univ_two,
    map_div₀, Complex.conj_ofReal]
  field_simp [hn]
  linear_combination 2 * (x 0 * conj (y 0) + x 1 * conj (y 1)) * hs

/-- Optimize the triangle score on the phases of the three sample covariances. -/
noncomputable def twoLookScore (x y z : TwoLookRow) : ℝ :=
  sSup (Set.range (cycleScore (trianglePhases (twoLookCovariance x y)
    (twoLookCovariance y z) (twoLookCovariance z x))))

theorem twoLook_score_high_iff {x y z : TwoLookRow} (hxy : inner ℂ x y ≠ 0)
    (hyz : inner ℂ y z ≠ 0) (hzx : inner ℂ z x ≠ 0) :
    3 * Real.sqrt 3 / 2 ≤ twoLookScore x y z ↔ 0 ≤ (rowClosure x y z).re := by
  have hrev (a b : TwoLookRow) : inner ℂ b a = conj (inner ℂ a b) :=
    (inner_conj_symm b a).symm
  have hn (a b : TwoLookRow) (h : inner ℂ a b ≠ 0) : twoLookCovariance a b ≠ 0 := by
    rw [twoLookCovariance, hrev a b]
    exact mul_ne_zero (by norm_num) (fun he =>
      h ((starRingEnd ℂ).injective (he.trans (map_zero _).symm)))
  rw [twoLookScore, triangle_high_iff (hn x y hxy) (hn y z hyz) (hn z x hzx)]
  have hprod : twoLookCovariance x y * twoLookCovariance y z * twoLookCovariance z x =
      (1/64 : ℂ) * conj (rowClosure x y z) := by
    simp only [twoLookCovariance, rowClosure, map_mul]
    rw [hrev x y, hrev y z, hrev z x]
    ring
  rw [hprod]
  norm_num [Complex.mul_re]

/-- The threshold event of the optimized, observed score has exactly the
probability of the real-part sign event. Null covariance edges may be discarded. -/
theorem twoLook_score_measure_eq_closure_measure
    (hnz : ∀ᵐ p : TwoLookRow × TwoLookRow × TwoLookRow ∂twoLookGaussian.prod (twoLookGaussian.prod twoLookGaussian),
      inner ℂ p.1 p.2.1 ≠ 0 ∧ inner ℂ p.2.1 p.2.2 ≠ 0 ∧ inner ℂ p.2.2 p.1 ≠ 0) :
    (twoLookGaussian.prod (twoLookGaussian.prod twoLookGaussian))
      {p | 3 * Real.sqrt 3 / 2 ≤ twoLookScore p.1 p.2.1 p.2.2} =
    (twoLookGaussian.prod (twoLookGaussian.prod twoLookGaussian))
      {p | 0 ≤ (rowClosure p.1 p.2.1 p.2.2).re} := by
  apply measure_congr
  filter_upwards [hnz] with p hp
  exact propext (twoLook_score_high_iff hp.1 hp.2.1 hp.2.2)

end PhaseLinking
