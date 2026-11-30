import PhaseLinking.Cycle
import PhaseLinking.Noise

namespace PhaseLinking

noncomputable section

/-- The three observations are oriented 0→1, 1→2 and 2→0. -/
def trianglePhases (a b c : ℂ) : Fin 3 → ℝ := ![a.arg, b.arg, c.arg]

theorem triangle_closure {a b c : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    closurePhase (trianglePhases a b c) = (a * b * c).arg := by
  unfold closurePhase
  rw [Fin.sum_univ_three, ← Complex.arg_coe_angle_toReal_eq_arg (a * b * c)]
  congr 1
  simp [trianglePhases, Real.Angle.coe_add, Complex.arg_mul_coe_angle, ha, hb, hc]

theorem triangle_optimum {a b c : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    sSup (Set.range (cycleScore (trianglePhases a b c))) =
      3 * Real.cos ((a * b * c).arg / 3) := by
  simpa [triangle_closure ha hb hc] using
    (cycleScore_isGreatest (by decide : 2 ≤ 3) (trianglePhases a b c)).csSup_eq

private theorem high_iff_sign (p : ℂ) :
    3 * Real.sqrt 3 / 2 ≤ 3 * Real.cos (p.arg / 3) ↔ 0 ≤ p.re := by
  have hφ : |p.arg| / 3 ∈ Set.Icc 0 Real.pi := by
    constructor
    · positivity
    · have hb := Real.Angle.abs_toReal_le_pi (p.arg : Real.Angle)
      rw [Complex.arg_coe_angle_toReal_eq_arg] at hb
      linarith [Real.pi_pos]
  have ht : Real.pi / 6 ∈ Set.Icc 0 Real.pi := by
    constructor <;> linarith [Real.pi_pos]
  have hc : Real.cos (p.arg / 3) = Real.cos (|p.arg| / 3) := by
    rw [← Real.cos_abs (p.arg / 3)]
    simp [abs_div]
  rw [hc, ← Complex.abs_arg_le_pi_div_two_iff]
  calc 3 * Real.sqrt 3 / 2 ≤ 3 * Real.cos (|p.arg| / 3)
      ↔ Real.cos (Real.pi / 6) ≤ Real.cos (|p.arg| / 3) := by rw [Real.cos_pi_div_six]; constructor <;> intro h <;> linarith
    _ ↔ |p.arg| / 3 ≤ Real.pi / 6 := Real.strictAntiOn_cos.le_iff_ge ht hφ
    _ ↔ |p.arg| ≤ Real.pi / 2 := by constructor <;> intro h <;> linarith

theorem triangle_high_iff {a b c : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    3 * Real.sqrt 3 / 2 ≤ sSup (Set.range (cycleScore (trianglePhases a b c))) ↔
      0 ≤ (a * b * c).re := by
  rw [triangle_optimum ha hb hc]
  exact high_iff_sign _

/-- For actual Gram observations, the optimized threshold event is a polynomial sign test. -/
theorem gram_triangle_high_iff {m : ℕ} (z : Observations 3 m)
    (h01 : gram z 0 1 ≠ 0) (h12 : gram z 1 2 ≠ 0) (h20 : gram z 2 0 ≠ 0) :
    3 * Real.sqrt 3 / 2 ≤ sSup (Set.range (cycleScore
      (trianglePhases (gram z 0 1) (gram z 1 2) (gram z 2 0)))) ↔
    0 ≤ (gram z 0 1 * gram z 1 2 * gram z 2 0).re := by
  exact triangle_high_iff h01 h12 h20

end
end PhaseLinking
