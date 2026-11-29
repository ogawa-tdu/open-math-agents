import H2MixedExponentSixteen
import H2ActualPath

/-! Consequences of the level-three obstruction for the actual coefficients
of a path terminating at the other repeated prime. -/
namespace Erdos1052H2Path
open Erdos1052H2Supply Erdos1052H2Supply.Support Erdos1052H2Sieve

private theorem sixteenth_mod {w : ℕ} (odd : Odd w) : w^16 % 64 = 1 := by
  have table : ∀ i : Fin 64, i.val%2 = 1 → i.val^16 % 64 = 1 := by decide +kernel
  have wo := Nat.odd_iff.mp odd
  have rest := table ⟨w%64,Nat.mod_lt _ (by decide)⟩ (by change (w%64)%2=1; omega)
  simpa only [Nat.pow_mod w 16 64] using rest

/-- At a w terminal, both the terminal and the common factor of the
extracted coefficients are restricted to single dyadic residue classes. -/
theorem ActualCoefficients.w_terminal_sixteen {n w z q r L c₀ d A J : ℕ} {cs : List ℕ}
    (cert : ActualCoefficients n z q r w L cs c₀ d A J)
    (cand : n ∈ Erdos1052H2Audit.candidates)
    (hs : ∀ p, p ∈ ({3967,w,z} : Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2 ∣ n)
    (zm : z % 3 = 2) (qs : q ∈ simple n) :
    r%32 = 1 ∧ d%64 = 2 ∧ A.gcd J % 64 = 2 := by
  obtain ⟨wp,w2,_⟩ := (hs w).mp (by simp)
  obtain ⟨rm,r2,_⟩ := mem_simple (trace_cofactors qs cert.path).1
  have rp := (Nat.mem_primeFactors.mp rm).1
  have div : r ∣ 1+w^n.factorization w := by
    rw [Nat.add_comm 1,cert.terminal_eq]
    exact dvd_mul_left r d
  obtain ⟨j,hj⟩ := candidate_w_row_progression_thirtytwo cand hs zm rp r2 div
  obtain ⟨k,hk⟩ := candidate_sixteen_dvd_w_exponent cand hs zm
  have pow64 : w^n.factorization w % 64 = 1 := by
    rw [hk,pow_mul,Nat.pow_mod,sixteenth_mod (wp.odd_of_ne_two w2),one_pow]
    decide
  have remainder : (d*r)%64 = 2 := by
    rw [←cert.terminal_eq,Nat.add_mod,pow64]
  have rlarge : 1 < r := rp.one_lt
  have re : r = 1+32*j := by omega
  obtain ⟨i,hi⟩ := cert.terminal_even
  have expand : d*r = d+64*(i*j) := by rw [re,hi]; ring
  rw [expand] at remainder
  have dd : d%64 = 2 := by simpa using remainder
  exact ⟨by omega, dd, cert.gcd_AJ ▸ dd⟩

#print axioms ActualCoefficients.w_terminal_sixteen
end Erdos1052H2Path
