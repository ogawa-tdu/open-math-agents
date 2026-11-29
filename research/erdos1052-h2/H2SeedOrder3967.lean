import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.Prime
import Lean.Elab.Tactic.Omega

/-! A binary shift cannot have two-power multiplicative order modulo 3967.
Indeed 3967 is three modulo four, while 2 is a square modulo 3967. -/

namespace Erdos1052SeedOrder3967
local instance : Fact (Nat.Prime 3967) := ⟨by norm_num⟩

private theorem no_square_neg_one (x : ZMod 3967) : x^2 ≠ -1 := by
  intro eq
  exact (ZMod.mod_four_ne_three_of_sq_eq_neg_one eq) (by decide)

private theorem dyadic_root (h : ℕ) (x : ZMod 3967) (hit : x^(2^h) = 1) :
    x = 1 ∨ x = -1 := by
  induction h generalizing x with
  | zero => exact Or.inl (by simpa using hit)
  | succ h ih =>
    have hit' : (x^2)^(2^h) = 1 := by
      calc
        _ = x^(2 * 2^h) := (pow_mul x 2 (2^h)).symm
        _ = x^(2^(h+1)) := by rw [Nat.pow_succ 2 h, Nat.mul_comm 2 (2^h)]
        _ = 1 := hit
    rcases ih (x^2) hit' with eq | eq
    · have factored : (x-1)*(x+1) = 0 := by linear_combination eq
      rcases mul_eq_zero.mp factored with l | r
      · exact Or.inl (sub_eq_zero.mp l)
      · right
        linear_combination r
    · exact False.elim (no_square_neg_one x eq)

private theorem two_pow_ne_neg_one (a : ℕ) : (2 : ZMod 3967)^a ≠ -1 := by
  intro bad
  apply no_square_neg_one ((63 : ZMod 3967)^a)
  calc
    _ = ((63 : ZMod 3967)^2)^a := by rw [← pow_mul, ← pow_mul, Nat.mul_comm a 2]
    _ = (2 : ZMod 3967)^a := by rw [show (63 : ZMod 3967)^2 = 2 by decide]
    _ = -1 := bad

/-- This obstruction holds for every exponent a, without requiring that the
binary shift be prime. -/
theorem fermat_dyadic_ne_one_mod_3967 (a h : ℕ) :
    (2^a+1)^(2^h) % 3967 ≠ 1 := by
  intro hm
  have hit : ((2 : ZMod 3967)^a+1)^(2^h) = 1 := by
    simpa only [ZMod.natCast_mod, Nat.cast_pow, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
      using congrArg (fun t : ℕ => (t : ZMod 3967)) hm
  have two : (2 : ZMod 3967) ≠ 0 := by decide
  rcases dyadic_root h _ hit with plus | minus
  · apply pow_ne_zero a two
    linear_combination plus
  · cases a with
    | zero => exact (by decide : (2 : ZMod 3967)^0+1 ≠ -1) minus
    | succ a =>
      rw [pow_succ] at minus
      have prod : ((2 : ZMod 3967)^a + 1)*2 = 0 := by linear_combination minus
      have zero := (mul_eq_zero.mp prod).resolve_right two
      apply two_pow_ne_neg_one a
      linear_combination zero

/-- Divisibility form, with the two-power exponent named independently. -/
theorem not_dvd_sub_one {a z g : ℕ} (_ha : 0 < a) (hz : z = 2^a+1)
    (hg : ∃ h : ℕ, g = 2^h) : ¬ 3967 ∣ z^g - 1 := by
  obtain ⟨h,rfl⟩ := hg
  subst z
  rintro ⟨k,hk⟩
  have hp : 0 < ((2 : ℕ)^a+1)^(2^h) := pow_pos (Nat.succ_pos _) _
  apply fermat_dyadic_ne_one_mod_3967 a h
  omega

#print axioms fermat_dyadic_ne_one_mod_3967
#print axioms not_dvd_sub_one
end Erdos1052SeedOrder3967
