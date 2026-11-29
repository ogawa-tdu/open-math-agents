import H2SeedForest
import SeedForestReceiver

namespace Erdos1052H2SeedForest
open Erdos1052H2Supply Erdos1052H2Supply.Support Erdos1052SeedActual

private theorem odd_R {n : ℕ} (candidate : n∈Erdos1052H2Audit.candidates) :
    Odd (n.factorization 3967) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hR,_⟩ := candidate
  exact hR

private theorem avoids_3968 {q t z : ℕ} (qt : q≤t) (large : 4*z≤q+1)
    (tp : t.Prime) (zp : z.Prime) (z2 : z≠2) (zmod : z%3=2) (zlo : 6<z) : ¬t∣3968 := by
  have zodd := zp.odd_of_ne_two z2
  obtain ⟨u,hu⟩ := zodd
  have tlo : 31<t := by omega
  rw [show (3968:ℕ)=2^7*31 by decide]
  intro d
  rcases tp.dvd_mul.mp d with d|d
  · have d2 : t∣2 := tp.dvd_of_dvd_pow d
    have := Nat.le_of_dvd (by decide : 0<2) d2
    omega
  · have := Nat.le_of_dvd (by decide : 0<31) d
    omega

theorem candidate_fermat_terminal {n w z : ℕ} (candidate : n∈Erdos1052H2Audit.candidates)
    (hS : ∀ p, p∈({3967,w,z}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (zmod : z%3=2) (hz : z=2^(n.factorization 2)+1) (wz : ¬z∣1+w^n.factorization w) :
    ∃ q∈simple n, q∉inside n z ∧ z∣q+1 ∧ 4*z≤q+1 ∧
      ∃ t∈simple n, t∉inside n z ∧ q≤t ∧ Relation.ReflTransGen (upstream n) q t ∧
        (3968*t∣3967^(n.factorization 3967)+1 ∨ 2*t∣w^(n.factorization w)+1) := by
  obtain ⟨perf,_,_,data⟩ := candidate_data candidate
  obtain ⟨zp,z2,zsq⟩ := (hS z).mp (by simp)
  obtain ⟨zlo,glo,_⟩ := data z zp z2 zsq zmod
  obtain ⟨q,qs,out,div,large⟩ := candidate_fermat_external candidate hS zmod hz wz
  obtain ⟨t,ts,tout,qt,path,rwDiv⟩ := exterior_terminal perf hS hz zp glo qs out
  refine ⟨q,qs,out,div,large,t,ts,tout,qt,path,?_⟩
  have tspec := mem_simple ts
  have tp := Nat.prime_of_mem_primeFactors tspec.1
  rcases rwDiv with dr|dw
  · left
    have rd : 3968∣3967^(n.factorization 3967)+1 := by
      simpa using (odd_R candidate).nat_add_dvd_pow_add_pow 3967 1
    have nd := avoids_3968 qt large tp zp z2 zmod zlo
    exact (tp.coprime_iff_not_dvd.mpr nd).symm.mul_dvd_of_dvd_of_dvd rd dr
  · right
    obtain ⟨wp,w2,_⟩ := (hS w).mp (by simp)
    have two : 2∣w^(n.factorization w)+1 :=
      even_iff_two_dvd.mp ((wp.odd_of_ne_two w2).pow.add_one)
    exact (Nat.coprime_two_left.mpr (tp.odd_of_ne_two tspec.2.1)).mul_dvd_of_dvd_of_dvd two dw

end Erdos1052H2SeedForest
#print axioms Erdos1052H2SeedForest.candidate_fermat_terminal
