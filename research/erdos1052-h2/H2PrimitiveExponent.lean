import Mathlib.NumberTheory.LegendreSymbol.Basic

namespace Erdos1052DirectBudget

/-- In the nonresidue case the actual supplying exponent is an odd multiple
of 2^(a-1), and the corresponding primitive layer already supplies z. -/
theorem primitive_exponent {z w f a : ℕ} (zp : z.Prime) (seed : z = 2^a+1)
    (a2 : 2 ≤ a) (ns : ¬IsSquare (w : ZMod z)) (donor : z ∣ w^f+1) :
    z ∣ w^(2^(a-1))+1 ∧ w^(2^(a-1))+1 ∣ w^f+1 := by
  let _ : Fact z.Prime := ⟨zp⟩
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let D := 2^(a-1)
  have ha : a-1+1 = a := by omega
  have double : 2^a = 2*D := by
    conv_lhs => rw [←ha, pow_succ]
    exact Nat.mul_comm _ _
  have half : z/2 = D := by rw [seed, double]; omega
  have wn : (w : ZMod z) ≠ 0 := by intro h; apply ns; rw [h]; exact ⟨0, by simp⟩
  have half_ne : (w : ZMod z)^D ≠ 1 := by
    rw [← half]
    exact fun h => ns ((ZMod.euler_criterion z wn).mpr h)
  have minus : (w : ZMod z)^D = -1 := by
    rcases ZMod.pow_div_two_eq_neg_one_or_one z wn with h|h <;> rw [half] at h
    · exact (half_ne h).elim
    · exact h
  have full : (w : ZMod z)^(2^a) = 1 := by
    rw [double, Nat.mul_comm 2, pow_mul, minus]
    simp
  have ord : orderOf (w : ZMod z) = 2*D := by
    rw [←double, ←ha]
    exact orderOf_eq_prime_pow half_ne (by simpa [ha] using full)
  have fd : (w : ZMod z)^f = -1 := by
    have h := (ZMod.natCast_eq_zero_iff _ _).mpr donor
    push_cast at h
    exact eq_neg_of_add_eq_zero_left h
  have finite : IsOfFinOrder (w : ZMod z) :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨2^a, by positivity, full⟩
  have hmod := finite.pow_eq_pow_iff_modEq.mp (fd.trans minus.symm)
  rw [ord] at hmod
  have hd : 0 < D := Nat.pow_pos (by decide)
  change f % (2*D) = D % (2*D) at hmod
  have frem : f % (2*D) = D := hmod.trans (Nat.mod_eq_of_lt (by omega))
  have decomp := Nat.mod_add_div f (2*D)
  rw [frem] at decomp
  have fac : f = D*(2*(f/(2*D))+1) := by
    calc
      f = D + 2*D*(f/(2*D)) := decomp.symm
      _ = _ := by ring
  constructor
  · apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    rw [minus,neg_add_cancel]
  · have odd : Odd (2*(f/(2*D))+1) := ⟨_, rfl⟩
    have divides := odd.nat_add_dvd_pow_add_pow (w^D) 1
    simpa only [one_pow, ←pow_mul, ←fac] using divides

end Erdos1052DirectBudget
