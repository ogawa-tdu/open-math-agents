import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.NormNum.Prime

namespace Erdos1052H2SupplierResidues
set_option maxRecDepth 2400
set_option maxHeartbeats 800000

/-- The isolated residue and valuation requirements for a supplier of 3967
allow primes with binary cost one at every prescribed positive 3967-adic cost. -/
theorem unbounded_supplier_primes {k : ℕ} (hk : 0<k) (bound : ℕ) :
    ∃ q > bound, q.Prime ∧ q%3=1 ∧ (q+1).factorization 2=1 ∧
      (q+1).factorization 3967=k := by
  let a := 2*3967^k-1
  let m := 12*3967^(k+1)
  have rp : Nat.Prime 3967 := by norm_num
  have xp : 0<(3967:ℕ)^k := by positivity
  have eq : a+1=2*3967^k := by dsimp [a]; omega
  have mod3 : 3967^k ≡ 1 [MOD 3] := by
    simpa only [one_pow] using ((by decide : (3967:ℕ) ≡ 1 [MOD 3]).pow k)
  change 3967^k%3=1 at mod3
  have a3 : a%3=1 := by omega
  have c2 : a.Coprime 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).symm
  have c3 : a.Coprime 3 := ((show Nat.Prime 3 by decide).coprime_iff_not_dvd.mpr (by omega)).symm
  have rd : 3967∣a+1 := eq ▸ dvd_mul_of_dvd_right (dvd_pow_self 3967 hk.ne') 2
  have cr : a.Coprime 3967 := (rp.coprime_iff_not_dvd.mpr
    (fun h => rp.not_dvd_one ((Nat.dvd_add_right h).mp rd))).symm
  have cop : a.Coprime m := (c2.mul_right (c2.mul_right c3)).mul_right (cr.pow_right (k+1))
  obtain ⟨q,lo,pp,res⟩ := Nat.forall_exists_prime_gt_and_modEq bound (q:=m) (a:=a)
    (by dsimp [m]; positivity) cop
  have m3 : 3∣m := (by decide : 3∣12).trans (dvd_mul_right 12 _)
  have q3 := Nat.ModEq.of_dvd m3 res
  have shift := res.add_right 1
  rw [eq] at shift
  have m4 : 4∣m := (by decide : 4∣12).trans (dvd_mul_right 12 _)
  have xo : Odd ((3967:ℕ)^k) := (by decide : Odd (3967:ℕ)).pow
  have dv2 := (shift.dvd_iff ((by decide : 2∣4).trans m4)).mpr (dvd_mul_right 2 _)
  have no4 : ¬4∣q+1 := by
    intro h
    have four := (shift.dvd_iff m4).mp h
    refine (show ∀ x : ℕ, Odd x → ¬4∣2*x from ?_) _ xo four
    rintro x ⟨i, rfl⟩ ⟨j, hj⟩
    exact (by omega : ∀ i j : ℕ, 2*(2*i+1) ≠ 4*j) i j hj
  have f2lo := (Nat.prime_two.dvd_iff_one_le_factorization (Nat.succ_ne_zero q)).mp dv2
  have f2hi := (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.succ_ne_zero q) (k:=2)).not.mp no4
  have md : 3967^(k+1)∣m := dvd_mul_left _ _
  have rlo := (shift.dvd_iff ((pow_dvd_pow 3967 (Nat.le_succ k)).trans md)).mpr (dvd_mul_left _ _)
  have rhi : ¬3967^(k+1)∣q+1 := by
    intro h
    have high := (shift.dvd_iff md).mp h
    rw [pow_succ,Nat.mul_comm 2] at high
    exact (by decide : ¬3967∣2) ((Nat.mul_dvd_mul_iff_left xp).mp high)
  have low := (rp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero q)).mp rlo
  have high := (rp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero q)).not.mp rhi
  exact ⟨q,lo,pp,(show q%3=a%3 from q3).trans a3,
    Nat.le_antisymm (Nat.le_of_lt_succ (Nat.lt_of_not_ge f2hi)) f2lo,
    Nat.le_antisymm (Nat.le_of_lt_succ (Nat.lt_of_not_ge high)) low⟩

end Erdos1052H2SupplierResidues
#print axioms Erdos1052H2SupplierResidues.unbounded_supplier_primes
