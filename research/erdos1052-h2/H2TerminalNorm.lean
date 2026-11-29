import H2RTerminalGap
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Data.Nat.Factorization.Induction

namespace Erdos1052H2Path

local instance : Fact (Nat.Prime 3967) := ⟨by norm_num⟩

/-- An odd prime of the next shift below the exceptional 3968 terminal
splits in the quadratic field of discriminant -3967. -/
theorem R_terminal_norm_prime {e r p : ℕ} (he : Odd e)
    (eq : 3967^e + 1 = 3968*r) (pp : p.Prime) (p2 : p ≠ 2) (pd : p ∣ r+1) :
    legendreSym 3967 (p : ℤ) = 1 := by
  let : Fact p.Prime := ⟨pp⟩
  obtain ⟨k,hk⟩ := he
  have eq' : 63^2 + 3967*(3967^k)^2 = 3968*(r+1) := by
    rw [hk, Nat.mul_comm 2 k, pow_succ, pow_mul] at eq
    omega
  have dv : p ∣ 63^2 + 3967*(3967^k)^2 := eq' ▸ pd.trans (dvd_mul_left _ _)
  have zer := (ZMod.natCast_eq_zero_iff _ _).mpr dv
  push_cast at zer
  have nr : (3967 : ZMod p) ≠ 0 := by
    intro bad
    have dp : p ∣ 3967 := (ZMod.natCast_eq_zero_iff 3967 p).mp (by exact_mod_cast bad)
    obtain rfl := (Nat.prime_dvd_prime_iff_eq pp (by norm_num : Nat.Prime 3967)).mp dp
    rw [bad,zero_mul,add_zero] at zer
    exact (by decide : ¬3967 ∣ 3969) ((ZMod.natCast_eq_zero_iff 3969 3967).mp zer)
  have neg : (((-3967 : ℤ) : ZMod p)) ≠ 0 := by simpa using nr
  have form := legendreSym.eq_one_of_sq_sub_mul_sq_eq_zero (a := (-3967:ℤ))
    neg (pow_ne_zero k nr) (x := (63 : ZMod p)) (by push_cast; linear_combination zer)
  rw [legendreSym.at_neg p2, ZMod.χ₄_eq_neg_one_pow ((Nat.Prime.mod_two_eq_one_iff_ne_two pp).mpr p2)] at form
  have reciprocity := legendreSym.quadratic_reciprocity' (p:=p) (q:=3967) p2 (by decide)
  rw [Nat.mul_comm, pow_mul, show (-1:ℤ)^(3967/2) = -1 from (show Odd (3967/2 : ℕ) from ⟨991, by decide⟩).neg_one_pow] at reciprocity
  exact reciprocity.trans form

/-- All positive divisors satisfy the same character constraint, including
the even divisors. There is no restriction on the path length. -/
theorem R_terminal_norm_divisor {e r : ℕ} (he : Odd e) (eq : 3967^e + 1 = 3968*r) :
    ∀ v : ℕ, v ∣ r+1 → legendreSym 3967 (v : ℤ) = 1 := by
  apply Nat.recOnMul
  · simp
  · simp [legendreSym.at_one]
  · intro p pp dv
    by_cases p2 : p=2
    · subst p
      rw [show ((2:ℕ) : ℤ) = 2 from rfl,legendreSym.at_two (by decide)]
      decide
    exact R_terminal_norm_prime he eq pp p2 dv
  · intro a b ha hb dv
    rw [Nat.cast_mul,legendreSym.mul,ha ((dvd_mul_right _ _).trans dv),
      hb ((dvd_mul_left _ _).trans dv),one_mul]

theorem ActualCoefficients.R_terminal_norm {n z q r L c₀ d A J : ℕ} {cs : List ℕ}
    (cert : ActualCoefficients n z q r 3967 L cs c₀ d A J)
    (hc : n ∈ Erdos1052H2Audit.candidates) (hd : d=3968) :
    ∀ v : ℕ, v ∣ r+1 → legendreSym 3967 (v : ℤ)=1 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,oddR,_⟩ := hc
  exact R_terminal_norm_divisor oddR (hd ▸ cert.terminal_eq)

end Erdos1052H2Path

#print axioms Erdos1052H2Path.R_terminal_norm_prime
#print axioms Erdos1052H2Path.ActualCoefficients.R_terminal_norm
