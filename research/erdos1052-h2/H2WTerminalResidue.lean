import H2MixedExponentEight
import H2ActualPath

namespace Erdos1052H2Path
open Erdos1052H2Supply Erdos1052H2Supply.Support Erdos1052H2Sieve

private theorem eighth_mod {w : ℕ} (odd : Odd w) : w^8 % 32 = 1 := by
  have table : ∀ i : Fin 32, i.val%2 = 1 → i.val^8 % 32 = 1 := by decide +kernel
  have wo := Nat.odd_iff.mp odd
  have rest := table ⟨w%32,Nat.mod_lt _ (by decide)⟩ (by change (w%32)%2=1; omega)
  simpa only [Nat.pow_mod w 8 32] using rest

private theorem residue_product {r d : ℕ} (large : 1 < r) (label : 16 ∣ r-1)
    (de : Even d) (remainder : (d*r)%32=2) : r%16=1 ∧ d%32=2 := by
  obtain ⟨j,hj⟩ := label
  obtain ⟨i,hi⟩ := de
  have re : r = 1+16*j := by omega
  have expand : d*r = d+32*(i*j) := by rw [re,hi]; ring
  rw [expand] at remainder
  exact ⟨by omega,by simpa using remainder⟩

/-- On an actual trace terminating in the w-row, the terminal has residue one
modulo sixteen, and the common divisor of the path coefficients is two modulo
thirty-two. The terminal simple-prime membership is returned by extraction. -/
theorem ActualCoefficients.w_terminal_residues {n w z q r L c₀ d A J : ℕ} {cs : List ℕ}
    (cert : ActualCoefficients n z q r w L cs c₀ d A J)
    (cand : n ∈ Erdos1052H2Audit.candidates)
    (hs : ∀ p, p ∈ ({3967,w,z} : Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2 ∣ n)
    (zm : z % 3 = 2) (rs : r ∈ simple n) :
    r%16 = 1 ∧ d%32 = 2 ∧ A.gcd J % 32 = 2 := by
  obtain ⟨wp,w2,_⟩ := (hs w).mp (by simp)
  obtain ⟨rm,r2,_⟩ := mem_simple rs
  have rp := (Nat.mem_primeFactors.mp rm).1
  have div : r ∣ 1+w^n.factorization w := by
    rw [Nat.add_comm 1,cert.terminal_eq]
    exact dvd_mul_left r d
  have label := candidate_w_row_progression cand hs zm rp r2 div
  obtain ⟨k,hk⟩ := candidate_eight_dvd_w_exponent cand hs zm
  have pow32 : w^n.factorization w % 32 = 1 := by
    rw [hk,pow_mul,Nat.pow_mod,eighth_mod (wp.odd_of_ne_two w2),one_pow]
    decide
  have remainder : (d*r)%32=2 := by
    rw [←cert.terminal_eq,Nat.add_mod,pow32]
  obtain ⟨rr,dd⟩ := residue_product rp.one_lt label cert.terminal_even remainder
  exact ⟨rr,dd,cert.gcd_AJ ▸ dd⟩

#print axioms ActualCoefficients.w_terminal_residues
end Erdos1052H2Path
