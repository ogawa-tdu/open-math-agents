import Erdos1052_H2_Finite

/-! Valuations in the remaining explicit pair (w,z)=(21031,65537). -/
namespace Erdos1052H2Pair21031
open Erdos1052H2Supply Erdos1052H2Supply.Support
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem forced_factor {n p r : ℕ} (hn : n ≠ 0)
    (hprod : ∏ z ∈ n.primeFactors, (1 + z ^ n.factorization z) = 2 * n)
    (hp : p.Prime) (hpn : p ∣ n) (hr : r.Prime) (hr2 : r ≠ 2)
    (hdiv : r ∣ 1 + p ^ n.factorization p) : r ∣ n := by
  have hmem := Nat.mem_primeFactors.mpr ⟨hp,hpn,hn⟩
  have h := Finset.dvd_prod_of_mem (fun z => 1 + z ^ n.factorization z) hmem
  rw [hprod] at h
  exact (hr.dvd_mul.mp (hdiv.trans h)).resolve_left
    (fun hd => hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hd))

private theorem power_residue {b p e k r : ℕ} [NeZero p] (he : e % k = r)
    (hk : (b : ZMod p) ^ k = 1) (hr : 1 + (b : ZMod p) ^ r = 0) :
    p ∣ 1 + b ^ e := by
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  have h : e = r + k * (e / k) := by rw [←he, Nat.mod_add_div]
  rw [h, pow_add, pow_mul, hk, one_pow, mul_one]
  exact hr




theorem exponents {n : ℕ} {S : Finset ℕ}
    (perf : ByUnitaryProduct n) (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (he : S={3967,21031,65537}) (hs : seven ⊆ simple n) :
    16 ∣ n.factorization 21031 ∧ 16 ∣ n.factorization 65537 := by
  have cannot (q : ℕ) (qp : q.Prime) (q2 : q≠2) (notSeven : q∉seven)
      (away : q ∉ ({3967,21031,65537} : Finset ℕ)) (test : q<2223 ∨ q%3=2) : ¬ q∣n := by
    intro h
    have simpq := simple_of_dvd perf.2.ne' hS qp q2 h (he ▸ away)
    rcases test with h | h
    · exact (Nat.not_le_of_lt h) (simple_lower perf hs simpq notSeven)
    · have hm := simple_mod_three perf hs simpq
        (fun e => notSeven (e ▸ (by decide : 3∈seven)))
        (fun e => notSeven (e ▸ (by decide : 5∈seven)))
      omega
  have block (p q k r : ℕ) [NeZero q] (hpm : p∈S) (qp : q.Prime) (q2 : q≠2)
      (q7 : q∉seven) (qS : q∉({3967,21031,65537}:Finset ℕ)) (test : q<2223 ∨ q%3=2)
      (pos : (p:ZMod q)^k=1) (neg : 1+(p:ZMod q)^r=0) : n.factorization p % k ≠ r := by
    obtain ⟨pp,_,sq⟩ := (hS p).mp hpm
    have pd := (dvd_pow_self p (by decide : 2≠0)).trans sq
    intro hr
    exact cannot q qp q2 q7 qS test
      (forced_factor perf.2.ne' perf.1 pp pd qp q2 (power_residue hr pos neg))
  constructor
  · have pm : 21031 ∈ S := he ▸ (by decide)
    have h0 := block 21031 11 2 1 pm (by norm_num) (by decide) (by decide) (by decide)
      (by decide) (by reduce_mod_char) (by reduce_mod_char)
    have h1 := block 21031 241 4 2 pm (by norm_num) (by decide) (by decide) (by decide)
      (by decide) (by reduce_mod_char) (by reduce_mod_char)
    have h2 := block 21031 17 8 4 pm (by norm_num) (by decide) (by decide) (by decide)
      (by decide) (by reduce_mod_char) (by reduce_mod_char)
    have h3 := block 21031 97 16 8 pm (by norm_num) (by decide) (by decide) (by decide)
      (by decide) (by reduce_mod_char) (by reduce_mod_char)
    omega
  · have pm : 65537 ∈ S := he ▸ (by decide)
    have h0 := block 65537 11 2 1 pm (by norm_num) (by decide) (by decide) (by decide)
      (by decide) (by reduce_mod_char) (by reduce_mod_char)
    have h1 := block 65537 8681 4 2 pm (by norm_num) (by decide) (by decide) (by decide)
      (by decide) (by reduce_mod_char) (by reduce_mod_char)
    have h2 := block 65537 17 8 4 pm (by norm_num) (by decide) (by decide) (by decide)
      (by decide) (by reduce_mod_char) (by reduce_mod_char)
    have h3 := block 65537 257 16 8 pm (by norm_num) (by decide) (by decide) (by decide)
      (by decide) (by reduce_mod_char) (by reduce_mod_char)
    omega

end Erdos1052H2Pair21031
#print axioms Erdos1052H2Pair21031.exponents
