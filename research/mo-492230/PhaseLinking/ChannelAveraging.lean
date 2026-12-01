import PhaseLinking.TriangleScoreMean

/-! Equal-weight complete graphs and normalization by their number of edges. -/

namespace PhaseLinking

open MeasureTheory ProbabilityTheory Set
noncomputable section

def completeGraphExpectedScore (n m : ℕ) : ℝ :=
  ∫ z, optimizedScore (fun _ => 1) z ∂noiseLaw n m

/-- Expected optimized phase score per unordered pair of distinct channels. -/
def meanEdgeScore (n m : ℕ) : ℝ := completeGraphExpectedScore n m / n.choose 2

theorem normalize_channel_inequality {n : ℕ} (hn : 2 ≤ n) {a b : ℝ}
    (h : ((n : ℝ)-1)*a < ((n : ℝ)+1)*b) :
    a / (n+1).choose 2 < b / n.choose 2 := by
  have ha : 0 < (((n+1).choose 2 : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : 2 ≤ n+1)
  have hb : 0 < ((n.choose 2 : ℕ) : ℝ) := by exact_mod_cast Nat.choose_pos hn
  have hn' : 1 ≤ n := by omega
  have hNat := Nat.choose_mul_succ_eq n 2
  rw [show n+1-2 = n-1 by omega] at hNat
  have hc : (n.choose 2 : ℝ)*((n:ℝ)+1) = ((n+1).choose 2 : ℝ)*((n:ℝ)-1) := by
    exact_mod_cast (show _ from hNat)
  rw [div_lt_div_iff₀ ha hb]
  apply (mul_lt_mul_iff_left₀ (by positivity : 0 < (n:ℝ)+1)).mp
  calc
    _ = ((n+1).choose 2 : ℝ) * (((n:ℝ)-1)*a) := by linear_combination a*hc
    _ < _ := mul_lt_mul_of_pos_left h ha
    _ = _ := by ring

end
end PhaseLinking
