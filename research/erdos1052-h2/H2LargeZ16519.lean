import Erdos1052_H2_Finite

namespace Erdos1052LargeZ16519

open Erdos1052Certificate Erdos1052H2Supply Erdos1052H2Supply.Support
open Erdos1052H2Two Erdos1052MixedOdd

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1200000 in
/-- The three composite obstructions in the refined sieve give the complete
rounded charge of the W = 16519 fiber, including its infinite tail. -/
theorem charge : oddBill 16519 = 43902 := by decide +kernel

/-- In the triple-support forest, W = 16519 cannot coexist with a large
seed z. The bound on the z-fiber is uniform over every prime in this range. -/
theorem excluded {n z : ℕ} {S : Finset ℕ}
    (perf : ByUnitaryProduct n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (G : SimpleGraphInputs n S) (hs : S = {3967,16519,z})
    (hz : 2097153 ≤ z) (zm : z % 3 = 2)
    (hb : 32 ≤ padicValNat 2 n) : False := by
  have dat := fun q (hq : q ∈ roots n \ special) => generic_root_data G hq
  have budget : (4422 : ℚ)/10^8 < (43902 : ℚ)/10^9 + 2/(3*((z : ℚ)-1)) := by
    apply Erdos1052H2Mixed.costs_necessary perf hS G hs (by omega) (by decide) (by omega) hb
    · intro F sub hv
      have pk := fun q (h : q ∈ F) => (dat q (sub h)).2.2.2.1
      have he (q : ℕ) (h : q ∈ F) : Even (rootIndex q) :=
        even_iff_two_dvd.mpr (Nat.dvd_of_mod_eq_zero
          ((Erdos1052Certificate.exp_parity (hv q h) (dat q (sub h)).2.2.1).2 zm))
      have evenBudget := Erdos1052Triple.linear_even (by omega : 2 ≤ z) F rootIndex pk he hv
      have point : ∑ q ∈ F, pathWeight q ≤ ∑ q ∈ F, 2/((q:ℚ)-1) :=
        Finset.sum_le_sum (fun _ _ => min_le_right _ _)
      exact point.trans evenBudget
    · intro F sub hv
      have bill := odd_fiber_numeric (w := 16519) (by decide) (by decide) F rootIndex
        (fun q h => ⟨(dat q (sub h)).1, (dat q (sub h)).2.1, (dat q (sub h)).2.2.1⟩) hv
      rw [charge] at bill
      exact bill
  have hz' : (2097153 : ℚ) ≤ z := by exact_mod_cast hz
  have bound : 2/(3*((z : ℚ)-1)) ≤ 2/(3*(2097153-1)) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  norm_num at budget bound
  linarith only [budget, bound]

/-- The graph assumptions above follow from the small divisors and the unique
source of 31 in the original H2 branch. -/
theorem excluded_of_divisors {n z : ℕ} {S : Finset ℕ}
    (perf : ByUnitaryProduct n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hs : S = {3967,16519,z}) (hz : 2097153 ≤ z) (zm : z % 3 = 2)
    (hb : 32 ≤ padicValNat 2 n)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n)
    (h31 : 31 ∣ n) (h223 : 223 ∣ n) (h607 : 607 ∣ n)
    (h31source : ∀ q ∈ n.primeFactors, q ≠ 3967 → ¬ 31 ∣ 1 + q ^ n.factorization q) :
    False := by
  have hx : 3967 ∈ S := hs ▸ by simp
  have gap (q : ℕ) (hq : q ∈ S) (hn : q ≠ 3967) : 7756 ≤ q := by
    rw [hs] at hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with h | h | h
    · exact (hn h).elim
    · exact h ▸ (by decide : 7756 ≤ 16519)
    · exact h ▸ le_trans (by decide : 7756 ≤ 2097153) hz
  exact excluded perf hS (simple_graph_inputs_of_h2 perf hS h3 h5 h7 h19 h31 h223 h607
    hx gap h31source) hs hz zm hb

/-- The moving-seed child itself supplies positivity and the lower bound on
the binary exponent, so the entire W = 16519 case is impossible. -/
theorem excluded_moving {n z : ℕ} {S : Finset ℕ}
    (perf : ByUnitaryProduct n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hs : S = {3967,z,16519}) (hz : 2097153 ≤ z) (zm : z % 3 = 2)
    (seed : z ∣ 2 ^ padicValNat 2 n + 1) (ha : 64 ∣ padicValNat 2 n)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n)
    (h31 : 31 ∣ n) (h223 : 223 ∣ n) (h607 : 607 ∣ n)
    (h31source : ∀ q ∈ n.primeFactors, q ≠ 3967 → ¬ 31 ∣ 1 + q ^ n.factorization q) :
    False := by
  have nonzero : padicValNat 2 n ≠ 0 := by
    intro he
    have small : z ∣ 2 := by simpa [he] using seed
    have upper := Nat.le_of_dvd (by decide : 0 < 2) small
    exact (by decide : ¬ 2097153 ≤ 2) (hz.trans upper)
  have lower : 32 ≤ padicValNat 2 n := by
    exact (by decide : 32 ≤ 64).trans (Nat.le_of_dvd (Nat.pos_of_ne_zero nonzero) ha)
  have hs' : S = {3967,16519,z} := by
    rw [hs]
    ext q
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact or_congr Iff.rfl or_comm
  exact excluded_of_divisors perf hS hs' hz zm lower h3 h5 h7 h19 h31 h223 h607 h31source

end Erdos1052LargeZ16519

#print axioms Erdos1052LargeZ16519.excluded_moving
