import Mathlib.NumberTheory.Multiplicity
import Mathlib.Data.Nat.Squarefree
import Mathlib.FieldTheory.Finite.Basic

namespace Erdos1052H2WTerminal

/-- An odd prime dividing both the exponent and its shifted power occurs twice in the shift. -/
theorem square_dvd_shift_of_dvd_exponent {p w f : ℕ} (hp : p.Prime) (hodd : p ≠ 2)
    (pf : p ∣ f) (prow : p ∣ w ^ f + 1) : p ^ 2 ∣ w ^ f + 1 := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, rfl⟩ := pf
  rw [Nat.mul_comm p k, pow_mul] at prow ⊢
  let x := w ^ k
  change p ∣ x ^ p + 1 at prow
  change p ^ 2 ∣ x ^ p + 1
  have zero := (ZMod.natCast_eq_zero_iff _ _).mpr prow
  push_cast at zero
  rw [ZMod.pow_card] at zero
  have base : p ∣ x + 1 := (ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; exact zero)
  have px : ¬ p ∣ x := fun h => hp.not_dvd_one ((Nat.dvd_add_right h).mp base)
  have lift := padicValNat.pow_add_pow (x := x) (y := 1) (hp.odd_of_ne_two hodd) base px (hp.odd_of_ne_two hodd)
  simp only [one_pow, padicValNat.self hp.one_lt] at lift
  have pre := hp.factorization_pos_of_dvd (by omega : x+1 ≠ 0) base
  apply (hp.pow_dvd_iff_le_factorization (by positivity : x^p+1 ≠ 0)).mpr
  simp only [Nat.factorization_def _ hp] at pre ⊢
  omega

/-- For an even exponent and odd base, a squarefree shifted power shares exactly 2
with the exponent. -/
theorem squarefree_shift_gcd {w f : ℕ} (ow : Odd w) (ef : Even f)
    (sq : Squarefree (1 + w^f)) : Nat.gcd f (1+w^f) = 2 := by
  have sub := sq.squarefree_of_dvd (Nat.gcd_dvd_right f (1+w^f))
  apply (Nat.Squarefree.ext_iff sub Nat.prime_two.squarefree).mpr
  intro p hp
  constructor
  · intro pd
    by_cases h : p=2
    · simp [h]
    have pf := pd.trans (Nat.gcd_dvd_left _ _)
    have prow := pd.trans (Nat.gcd_dvd_right _ _)
    have hs := square_dvd_shift_of_dvd_exponent hp h pf (by simpa [Nat.add_comm] using prow)
    exact ((Nat.squarefree_iff_prime_squarefree.mp sq p hp) (by simpa [pow_two,Nat.add_comm] using hs)).elim
  · intro d
    obtain rfl := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp d
    apply Nat.dvd_gcd (even_iff_two_dvd.mp ef)
    simpa [Nat.add_comm] using even_iff_two_dvd.mp ((ow.pow (n := f)).add_one)

end Erdos1052H2WTerminal

#print axioms Erdos1052H2WTerminal.squarefree_shift_gcd
