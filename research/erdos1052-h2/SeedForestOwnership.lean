import SeedForestFactors

namespace Erdos1052SeedFactors
open Erdos1052H2Supply Erdos1052H2Supply.Support

/-- The total exponent of an odd prime across all shifted factors equals
its exponent in n. -/
theorem valuation_sum {n z : ℕ} (perf : ByUnitaryProduct n) (z2 : z≠2) :
    (∑ p∈n.primeFactors,(1+p^(n.factorization p)).factorization z)=n.factorization z := by
  have h := congrArg (fun v : ℕ => v.factorization z) perf.1
  change (∏ p∈n.primeFactors,(1+p^(n.factorization p))).factorization z = _ at h
  rwa [Nat.factorization_prod (fun p _ => by omega),Finsupp.finsetSum_apply,
    Nat.factorization_mul (by decide) perf.2.ne',Finsupp.add_apply,Nat.prime_two.factorization,
    Finsupp.single_eq_of_ne z2,zero_add] at h

/-- Simple prime children cannot be shared by distinct parents, whether
the parents are simple or repeated in n. -/
theorem unique_owner {n q p r : ℕ} (perf : ByUnitaryProduct n) (hq : q∈simple n)
    (hp : p∈n.primeFactors) (hr : r∈n.primeFactors)
    (d₁ : q∣1+p^(n.factorization p)) (d₂ : q∣1+r^(n.factorization r)) : p=r := by
  by_contra ne
  have info := mem_simple hq
  have one := valuation_sum perf info.2.1
  rw [info.2.2] at one
  have qp := (Nat.mem_primeFactors.mp info.1).1
  let F := fun p : ℕ => (1+p^(n.factorization p)).factorization q
  have p1 : 0<F p := qp.factorization_pos_of_dvd (by omega) d₁
  have p2 : 0<F r := qp.factorization_pos_of_dvd (by omega) d₂
  have sub : ({p,r}:Finset ℕ)⊆n.primeFactors :=
    Finset.insert_subset hp (Finset.singleton_subset_iff.mpr hr)
  have both := Finset.sum_le_sum_of_subset (f:=F) sub
  rw [Finset.sum_pair ne] at both
  change (∑ p∈n.primeFactors,F p)=1 at one
  omega

theorem partial_budget {n z : ℕ} (perf : ByUnitaryProduct n) (z2 : z≠2)
    (T : Finset ℕ) (sub : T⊆simple n) :
    (∑ p∈T,(p+1).factorization z) ≤ n.factorization z := by
  have supp : T⊆n.primeFactors := fun p hp => (mem_simple (sub hp)).1
  rw [←valuation_sum perf z2]
  calc
    (∑ p∈T,(p+1).factorization z) = ∑ p∈T,(1+p^(n.factorization p)).factorization z := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [(mem_simple (sub hp)).2.2,pow_one,Nat.add_comm p 1]
    _ ≤ _ := Finset.sum_le_sum_of_subset supp

end Erdos1052SeedFactors
#print axioms Erdos1052SeedFactors.valuation_sum
#print axioms Erdos1052SeedFactors.unique_owner
#print axioms Erdos1052SeedFactors.partial_budget
