import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

/-! Finite certificates for the window above 19423 in the two classified
large-exponent H2 branches. See `high_window.md` for the forest argument. -/
namespace Erdos1052HighWindow

set_option maxHeartbeats 2000000 in
/-- All possible small prime shifts of the indicated form. -/
theorem low_shifts {t b : ℕ}
    (ht : t = 1 ∨ t = 223 ∨ t = 607 ∨ t = 3967 ∨ t = 7933 ∨ t = 8191)
    (hb : 1 ≤ b) (hb' : b ≤ 14)
    (hlo : 151 < 2^b*t-1) (hhi : 2^b*t-1 ≤ 19423) (hp : (2^b*t-1).Prime) :
    2^b*t-1 = 1213 ∨ 2^b*t-1 = 1783 ∨ 2^b*t-1 = 7933 ∨
    2^b*t-1 = 8191 ∨ 2^b*t-1 = 16381 ∨ 2^b*t-1 = 19423 := by
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> interval_cases b
  all_goals first | (solve | norm_num at hlo) | (solve | norm_num at hhi) |
    (solve | norm_num) | (solve | norm_num at hp)

def scale : ℕ := 10^10

/-- An upper bound for `scale * a / b`, for a positive denominator. -/
def upper (a b : ℕ) : ℕ := (scale * a + b - 1) / b

/-- Necessary for primality at all heights where this test is used. -/
def passes (p : ℕ) : Bool :=
  [3,5,7,11,13,23,29,37,79,83,89,97,181,211].all (fun d => p % d != 0)

/-- Scaled reciprocal-sum cap for a single path, including its starting prime. -/
def pathCap : ℕ → ℕ → ℕ
  | 0, p => upper 2 (p-1)
  | depth+1, p =>
    let short := [2,8,32,128].map (fun c => c*p-1)
    let next := (short.filter passes).map (fun r => pathCap depth r)
    upper 1 p + next.foldl max (upper 2 (224*p-2))

def smallStarts (fixedSeed : Bool) (w : ℕ) : List ℕ :=
  let oddParts := [1,223,3967,7933,16381,19423,w] ++ (if fixedSeed then [65537] else [])
  let starts := (List.range 19).flatMap (fun j => oddParts.map (fun t => 2^(j+1)*t-1))
  starts.filter (fun p => 19423 < p && p ≤ 2^19 && passes p)

def coverCap (k : ℕ) (fixedSeed : Bool) (w : ℕ) : ℕ :=
  let caps := (smallStarts fixedSeed w).map (pathCap 4) ++ List.replicate k (upper 2 (2^19))
  ((caps.insertionSort (· ≥ ·)).take k).sum

def fixedWidths : List ℕ := [20809,21031,22531,23011,24391]
def movingWidths : List ℕ := [15391,15619,16519,16651,17029,17839,18121,21031,22531]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
/-- The maximum over both lists is checked by kernel reduction. -/
theorem caps_checked :
    (fixedWidths.map (coverCap 7 true)).foldl max 0 = 868004 ∧
    (movingWidths.map (coverCap 3 false)).foldl max 0 = 852543 := by decide +kernel

def prefixProduct : ℚ :=
  (4/3)*(6/5)*(8/7)*(20/19)*(32/31)*(224/223)*(608/607)*
  (7934/7933)*(8192/8191)*(16382/16381)*(19424/19423)

def tailCap : ℚ := (9/4)*(171/2^28 + (20/2^33)/(1-2/2^11))
def nonsimpleCap : ℚ := 1/2^64 + 1/3967^3 + 2/15391^2

theorem strict_gap :
    (868004 : ℚ)/10^10 + tailCap + nonsimpleCap + 8/10^7 < 1-prefixProduct/2 := by
  norm_num [prefixProduct, tailCap, nonsimpleCap]

#print axioms low_shifts
#print axioms caps_checked
#print axioms strict_gap
end Erdos1052HighWindow
