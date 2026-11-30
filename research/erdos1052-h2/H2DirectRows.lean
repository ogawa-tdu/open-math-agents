import H2ExteriorBudget
import H2PrimitiveExponent

namespace Erdos1052DirectBudget
open Erdos1052H2Supply Erdos1052H2Supply.Support Erdos1052SeedFactors
open Erdos1052H2SeedForest Erdos1052SeedActual

/-- Factor any positive divisor of the full shifted product. Its simple
prime factors occur once, including when it is a proper part of a row. -/
theorem factor_divisor {n w z m : ℕ} (perf : ByUnitaryProduct n)
    (sup : ∀ p, p ∈ ({3967,w,z} : Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (hw : 3967 < w) (hz : w < z) (hm : m ≠ 0) (div : m ∣ 2*n) :
    m = 2^(m.factorization 2)*3967^(m.factorization 3967)*w^(m.factorization w)*
      z^(m.factorization z)*(∏ q ∈ children n m, q) := by
  classical
  let A : Finset ℕ := {2,3967,w,z}
  let F := fun p : ℕ => p^(m.factorization p)
  have subset : m.primeFactors ⊆ A ∪ children n m := by
    intro p hp
    by_cases h : p ∈ A
    · exact Finset.mem_union_left _ h
    · obtain ⟨pp, pd, _⟩ := Nat.mem_primeFactors.mp hp
      have nh : p ≠ 2 ∧ p ∉ ({3967,w,z} : Finset ℕ) := by simpa [A] using h
      have pn := (pp.dvd_mul.mp (pd.trans div)).resolve_left
        (fun d => nh.1 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp d))
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨hp,simple_of_dvd perf.2.ne' sup pp nh.1 pn nh.2⟩)
  have dis : Disjoint A (children n m) := Finset.disjoint_left.mpr (by
    intro p hp hc
    obtain ⟨_, p2, one⟩ := mem_simple (child_simple hc)
    rcases Finset.mem_insert.mp hp with e | rep
    · exact p2 e
    · obtain ⟨pp, _, sq⟩ := (sup p).mp rep
      have h := (pp.pow_dvd_iff_le_factorization perf.2.ne').mp sq
      omega)
  have factors : (∏ p ∈ children n m, F p) = ∏ p ∈ children n m, p := by
    apply Finset.prod_congr rfl
    intro p hp
    obtain ⟨pm,p2, one⟩ := mem_simple (child_simple hp)
    have pos := (Nat.prime_of_mem_primeFactors pm).factorization_pos_of_dvd hm (child_dvd hp)
    have le := (Nat.factorization_le_iff_dvd hm (mul_ne_zero (by decide) perf.2.ne')).mpr div p
    rw [Nat.factorization_mul (by decide) perf.2.ne', Finsupp.add_apply,
      Nat.prime_two.factorization, Finsupp.single_eq_of_ne p2, one] at le
    have val : m.factorization p = 1 := by omega
    simp [F,val]
  calc
    m = ∏ p ∈ m.primeFactors, F p := Nat.prod_primeFactors_pow_factorization hm
    _ = ∏ p ∈ A ∪ children n m, F p := Finset.prod_subset subset (fun p _ h => by
      have zero : m.factorization p = 0 := Finsupp.notMem_support_iff.mp
        (by simpa only [Nat.support_factorization] using h)
      simp [F,zero])
    _ = _ := by
      rw [Finset.prod_union dis, factors]
      simp [A,F, show 2 ≠ w by omega, show 2 ≠ z by omega, hw.ne, (hw.trans hz).ne,
        hz.ne, mul_assoc]

/-- The binary row and the w row consume all exterior z-mass. -/
theorem direct_saturation {n w z : ℕ} (perf : ByUnitaryProduct n)
    (sup : ∀ p, p ∈ ({3967,w,z} : Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (hw : 3967 < w) (hz : w < z) (seed : z=2^n.factorization 2+1)
    (donor : z ∣ w^n.factorization w+1)
    (total : ∑ p ∈ n.primeFactors \ inside n z, shiftWeight n z p = 2) :
    (w^n.factorization w+1).factorization z = 1 ∧
      ∀ p ∈ simple n, p ∉ inside n z → (p+1).factorization z = 0 := by
  obtain ⟨wp,w2,wsq⟩ := (sup w).mp (by simp)
  obtain ⟨zp,_,_⟩ := (sup z).mp (by simp)
  have wr := (wp.pow_dvd_iff_le_factorization perf.2.ne').mp wsq
  have ns : w ∉ simple n := fun h => by have := (mem_simple h).2.2; omega
  have td : 2 ∣ n := by
    by_contra h
    rw [Nat.factorization_eq_zero_of_not_dvd h, pow_zero] at seed
    omega
  have tm : 2 ∈ n.primeFactors \ inside n z := Finset.mem_sdiff.mpr
    ⟨Nat.mem_primeFactors.mpr ⟨Nat.prime_two,td,perf.2.ne'⟩,
     fun h => (mem_simple (simpleVisits_subset n z h)).2.1 rfl⟩
  have wm : w ∈ n.primeFactors \ inside n z := Finset.mem_sdiff.mpr
    ⟨Nat.mem_primeFactors.mpr ⟨wp,(dvd_pow_self _ (by decide : 2≠0)).trans wsq,perf.2.ne'⟩,
     fun h => ns (simpleVisits_subset n z h)⟩
  have one : shiftWeight n z 2 = 1 := by
    simp only [shiftWeight,Nat.add_comm 1,←seed,zp.factorization_self]
  have pos : 0 < shiftWeight n z w := zp.factorization_pos_of_dvd (by omega)
    (by simpa [Nat.add_comm] using donor)
  obtain ⟨single, rest⟩ := Erdos1052H2Exterior.two_slots tm wm w2 one pos total
  refine ⟨by simpa only [shiftWeight, Nat.add_comm 1] using single, ?_⟩
  intro p ps outside
  have info := mem_simple ps
  have h := rest p (Finset.mem_sdiff.mpr ⟨info.1, outside⟩) info.2.1 (fun e => ns (e ▸ ps))
  simpa only [shiftWeight,info.2.2,pow_one,Nat.add_comm 1] using h

end Erdos1052DirectBudget
