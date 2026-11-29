import H2ActualPath
import H2WTerminal
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Ring.GeomSum

namespace Erdos1052H2Path
open Erdos1052H2Supply Erdos1052H2Supply.Support

/-- If the half of an odd-base shifted power is prime, the exponent is a
power of two. This includes the case f = 1. -/
theorem power_of_two_of_prime_half {w f r : ℕ} (wodd : Odd w) (wlarge : 3 ≤ w)
    (rp : r.Prime) (eq : w ^ f + 1 = 2 * r) : ∃ j : ℕ, f = 2 ^ j := by
  have fn : f ≠ 0 := by
    rintro rfl
    have h := rp.two_le
    simp only [pow_zero] at eq
    omega
  obtain ⟨j, m, hm, ef⟩ := Nat.exists_eq_two_pow_mul_odd fn
  refine ⟨j, ?_⟩
  let x := w ^ (2 ^ j)
  have xe : x ^ m + 1 = 2 * r := by simpa only [ef, pow_mul, x] using eq
  have xlarge : 3 ≤ x := by
    have e : 1 ≤ (2:ℕ)^j := Nat.one_le_pow _ _ (by decide)
    exact wlarge.trans (by simpa only [pow_one, x] using
      (Nat.pow_le_pow_right (by omega : 0 < w) e))
  have xodd : Odd x := wodd.pow
  obtain ⟨t, ht⟩ := xodd
  have hdiv : x + 1 ∣ x ^ m + 1 := by simpa only [one_pow] using hm.nat_add_dvd_pow_add_pow x 1
  have eqtwo : x + 1 = 2 * (t + 1) := by omega
  rw [xe, eqtwo] at hdiv
  have div : t + 1 ∣ r := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hdiv
  have prime := rp.eq_one_or_self_of_dvd _ div
  have tr : t + 1 = r := by omega
  have eqx : x ^ m = x := by omega
  have mpos : 0 < m := by obtain ⟨k,hk⟩ := hm; omega
  have mone : m = 1 := by
    by_contra! h
    have hh := Nat.pow_lt_pow_right (by omega : 1 < x) (by omega : 1 < m)
    rw [pow_one, eqx] at hh
    omega
  simpa [mone] using ef

/-- At an actual w terminal with d = 2 the surviving exponent is a power of two. -/
theorem ActualCoefficients.power_of_two_of_terminal_two {n w z q r L c₀ d A J : ℕ}
    {cs : List ℕ} (cert : ActualCoefficients n z q r w L cs c₀ d A J)
    (hs : ∀ p, p ∈ ({3967,w,z} : Finset ℕ) ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (qs : q ∈ simple n) (d2 : d = 2) : ∃ j : ℕ, n.factorization w = 2 ^ j := by
  obtain ⟨wp, wn, _⟩ := (hs w).mp (by simp)
  have wlarge : 3 ≤ w := by have h := wp.two_le; omega
  have rs := (trace_cofactors qs cert.path).1
  have rp := Nat.prime_of_mem_primeFactors (mem_simple rs).1
  exact power_of_two_of_prime_half (wp.odd_of_ne_two wn) wlarge rp (d2 ▸ cert.terminal_eq)

#print axioms power_of_two_of_prime_half
#print axioms ActualCoefficients.power_of_two_of_terminal_two

/-- Primes equal to 5 modulo 8 cannot divide one plus a fourth power. -/
theorem no_quartic_at_five {w f p : ℕ} (hp : p.Prime) (hmod : p % 8 = 5)
    (quad : 4 ∣ f) : ¬ p ∣ 1 + w ^ f := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, rfl⟩ := quad
  intro hd
  have zero := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at zero
  let x := (w : ZMod p)^k
  have quartic : x ^ 4 = -1 := by
    apply eq_neg_of_add_eq_zero_right
    change 1 + ((w : ZMod p)^k) ^ 4 = 0
    rw [← pow_mul, Nat.mul_comm k 4]
    exact zero
  have xn : x ≠ 0 := by rintro h; simp [h] at quartic
  let m := 2 * (p/8) + 1
  have fac : p - 1 = 4*m := by dsimp [m]; omega
  have oddm : Odd m := ⟨p/8, rfl⟩
  have ne : (-1 : ZMod p) ≠ 1 := by
    intro eq
    have hz : ((2:ℕ) : ZMod p) = 0 := by push_cast; linear_combination -eq
    have small := Nat.le_of_dvd (by decide : 0<2) ((ZMod.natCast_eq_zero_iff _ _).mp hz)
    omega
  have FLT := ZMod.pow_card_sub_one_eq_one xn
  rw [fac, pow_mul, quartic, oddm.neg_one_pow] at FLT
  exact ne FLT

#print axioms no_quartic_at_five

/-- Removing one prime terminal cannot remove both factors of a shifted odd
power. Each factor is at least x+1 for x≥3 and an odd exponent at least 3. -/
theorem cofactor_ge_odd_component {x m r d : ℕ} (xl : 3 ≤ x) (ml : 3 ≤ m)
    (odd : Odd m) (rp : r.Prime) (eq : x ^ m + 1 = d * r) : x + 1 ≤ d := by
  have dv : x + 1 ∣ x ^ m + 1 := by simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow x 1
  obtain ⟨Q, hQ⟩ := dv
  have x3 := Nat.pow_le_pow_right (by omega : 0 < x) ml
  have Qlarge : x + 1 ≤ Q := by
    apply Nat.le_of_mul_le_mul_left ?_ (by omega : 0 < x+1)
    rw [← hQ]
    nlinarith [Nat.mul_le_mul_left (x*x) xl, Nat.mul_le_mul_left x xl]
  have dpos : 0 < d := by
    cases d with
    | zero => simp at eq
    | succ _ => omega
  have dr : r ∣ (x+1)*Q := by rw [← hQ, eq]; exact dvd_mul_left _ _
  rcases rp.dvd_mul.mp dr with l | u
  · have dv := Nat.mul_dvd_mul l (dvd_refl Q)
    rw [← hQ, eq, Nat.mul_comm d r] at dv
    exact Qlarge.trans (Nat.le_of_dvd dpos (Nat.dvd_of_mul_dvd_mul_left rp.pos dv))
  · have dv := Nat.mul_dvd_mul (dvd_refl (x+1)) u
    rw [← hQ, eq] at dv
    exact Nat.le_of_dvd dpos (Nat.dvd_of_mul_dvd_mul_left rp.pos (by simpa only [Nat.mul_comm _ r] using dv))

/-- In particular for any odd divisor m>1 of the exponent, the terminal
quotient is at least the shift of the complementary power. -/
theorem terminal_quotient_lower {b v m r d : ℕ} (bl : 3 ≤ b) (vn : v ≠ 0)
    (odd : Odd m) (ml : 3 ≤ m) (mv : m ∣ v) (rp : r.Prime)
    (eq : b ^ v + 1 = d * r) : b ^ (v/m) + 1 ≤ d := by
  have full : v/m*m=v := Nat.div_mul_cancel mv
  have kpos : 1 ≤ v/m := by
    apply Nat.pos_of_ne_zero
    intro zero
    rw [zero, Nat.zero_mul] at full
    exact vn full.symm
  have xl : 3 ≤ b^(v/m) := bl.trans (by
    simpa only [pow_one] using (Nat.pow_le_pow_right (by omega : 0 < b) kpos))
  apply cofactor_ge_odd_component xl ml odd rp
  simpa only [← pow_mul, full] using eq

#print axioms terminal_quotient_lower
end Erdos1052H2Path
