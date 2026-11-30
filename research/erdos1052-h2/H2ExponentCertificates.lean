import H2ExponentArithmetic
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Data.List.Prime

/-! Kernel-checked primality for all numerical labels of the mixed-exponent descent. -/
namespace Erdos1052H2ExponentCert

private theorem modularPower_lt {p : ℕ} (hp : 1 < p) (fuel x e : ℕ) :
    modularPower p fuel x e < p := by
  induction fuel generalizing x e with
  | zero => exact hp
  | succ f ih =>
    rw [modularPower]
    split_ifs
    · exact hp
    · exact ih _ _
    · exact Nat.mod_lt _ (by omega)

private theorem modularPower_cast (p fuel x e : ℕ) (bound : e < 2^fuel) :
    ((modularPower p fuel x e : ℕ) : ZMod p) = (x : ZMod p)^e := by
  induction fuel generalizing x e with
  | zero =>
    have zero : e = 0 := by simpa using bound
    simp [zero, modularPower]
  | succ f ih =>
    rw [pow_succ] at bound
    have smaller : e/2 < 2^f := by omega
    by_cases z : e = 0
    · simp [z, modularPower]
    · rw [modularPower, if_neg z]
      split_ifs with h
      · rw [ih _ _ smaller]
        simp only [ZMod.natCast_mod, Nat.cast_mul]
        rw [←pow_two, ←pow_mul]
        congr 1
        omega
      · simp only [ZMod.natCast_mod, Nat.cast_mul]
        rw [ih _ _ smaller]
        simp only [ZMod.natCast_mod, Nat.cast_mul]
        rw [←pow_two, ←pow_mul, ←pow_succ]
        congr 1
        omega

/-- Interpret the checked modular squaring result as a natural-number congruence. -/
theorem modularPower_modEq (p fuel x e : ℕ) (bound : e < 2^fuel) :
    modularPower p fuel x e ≡ x^e [MOD p] :=
  (ZMod.natCast_eq_natCast_iff _ _ _).mp (by
    simpa only [Nat.cast_pow] using modularPower_cast p fuel x e bound)

private theorem modularPower_eq_one_iff (p f x e : ℕ) (hp : 1 < p) (bound : e < 2^f) :
    modularPower p f x e = 1 ↔ (x : ZMod p)^e = 1 := by
  rw [←modularPower_cast p f x e bound]
  constructor
  · intro h
    simp [h]
  · intro h
    calc
      modularPower p f x e = ((↑(modularPower p f x e) : ZMod p)).val :=
        (ZMod.val_natCast_of_lt (modularPower_lt hp f x e)).symm
      _ = ((↑(1 : ℕ) : ZMod p)).val := by simpa using congrArg ZMod.val h
      _ = 1 := ZMod.val_natCast_of_lt hp

/-- A recursive list of complete Lucas certificates, checked at the chosen bit bound. -/
theorem lucas_sound (fuel : ℕ) (certs : List Entry)
    (verified : certs.all (validEntryWithFuel fuel (certs.map Prod.fst)) = true) :
    ∀ p ∈ certs.map Prod.fst, p.Prime := by
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro mem
    obtain ⟨⟨_,a,fs⟩,hm,rfl⟩ := List.mem_map.mp mem
    rename_i p
    have data := List.all_eq_true.mp verified (p,a,fs) hm
    change validEntryWithFuel fuel (certs.map Prod.fst) (p,a,fs) = true at data
    by_cases small : p = 2
    · subst p
      exact Nat.prime_two
    simp only [validEntryWithFuel,if_neg small,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at data
    rcases data with ⟨⟨⟨large,bound,prod⟩,full⟩,sub⟩
    apply lucas_primality p (a : ZMod p)
    · exact (modularPower_eq_one_iff p fuel a (p-1) (by omega) bound).mp full
    · intro q hq hd
      have labels (t : ℕ) (ht : t ∈ fs) : t < p ∧ t ∈ certs.map Prod.fst := by
        have val := List.all_eq_true.mp sub t (by simpa using ht)
        simp only [Bool.and_eq_true, decide_eq_true_eq] at val
        exact val.1
      have memq : q ∈ fs := mem_list_primes_of_dvd_prod (Nat.prime_iff.mp hq)
        (fun t ht => Nat.prime_iff.mp (ih t (labels t ht).1 (labels t ht).2))
        (prod ▸ hd)
      have cv := List.all_eq_true.mp sub q (by simpa using memq)
      simp only [Bool.and_eq_true] at cv
      have low := (Nat.div_le_self (p-1) q).trans_lt bound
      have neq : modularPower p fuel a ((p-1)/q) ≠ 1 := by
        simpa only [Bool.not_eq_true', beq_eq_false_iff_ne] using cv.2
      exact fun he => neq ((modularPower_eq_one_iff p fuel a ((p-1)/q) (by omega) low).mpr he)

/-- Every label that occurs on the finite descent paths is a prime number. -/
theorem label_prime {p : ℕ} (h : p ∈ primes) : p.Prime :=
  lucas_sound 64 entries entries_checked p (of_decide_eq_true (List.all_eq_true.mp labels_checked p h))

#print axioms label_prime
end Erdos1052H2ExponentCert
