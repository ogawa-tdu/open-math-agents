import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime

/-! Finite arithmetic for the two-path window. The forest cover and the uniform
tail bound used to obtain the hypotheses below are proved in the companion note. -/
namespace Erdos1052TwoPathWindow

set_option maxHeartbeats 2000000 in
theorem small_shift_sieve {t b : ℕ}
    (ht : t = 1 ∨ t = 223 ∨ t = 607 ∨ t = 3967 ∨ t = 7933 ∨ t = 8191)
    (hb : 1 ≤ b) (hb' : b ≤ 13)
    (hlo : 151 < 2^b*t-1) (hhi : 2^b*t-1 < 15000) (hp : (2^b*t-1).Prime) :
    2^b*t-1 = 1213 ∨ 2^b*t-1 = 1783 ∨ 2^b*t-1 = 7933 ∨ 2^b*t-1 = 8191 := by
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> interval_cases b
  all_goals first | (solve | norm_num at hlo) | (solve | norm_num at hhi) | (solve | norm_num) | (solve | norm_num at hp)

def shortTail : ℚ :=
  (9/4) * (96 / 2^23 + (20 / 2^33) / (1 - 2 / 2^11))

def otherRows : ℚ := 1 / 2^16 + 1 / 3967^3 + 3 / 7756^2

def largerCover : ℚ := 1 / 7933 + 2 / 63462 + 2 / 8190

def smallerCover : ℚ := 2 / 8190 + 2 / 14999

def initialProduct : ℚ := (4/3) * (6/5) * (8/7) * (20/19) * (32/31) * (224/223) * (608/607)

theorem window_gap :
    (6 / 1000000 : ℚ) + max largerCover smallerCover + shortTail + otherRows
      < 1 - initialProduct / 2 := by
  norm_num [largerCover, smallerCover, initialProduct, shortTail, otherRows, max_def]

#print axioms small_shift_sieve
#print axioms window_gap
end Erdos1052TwoPathWindow
