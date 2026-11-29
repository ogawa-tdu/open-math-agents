import PairModThree
import SeedForestContraction

namespace Erdos1052SeedFactors
open Erdos1052H2Supply Erdos1052H2Supply.Support Erdos1052SeedForest

def children (n m : ℕ) : Finset ℕ := m.primeFactors.filter (· ∈ simple n)

theorem child_simple {n m q : ℕ} (h : q∈children n m) : q∈simple n :=
  (Finset.mem_filter.mp h).2

theorem child_dvd {n m q : ℕ} (h : q∈children n m) : q∣m :=
  (Nat.mem_primeFactors.mp (Finset.mem_filter.mp h).1).2.1

theorem split {n m z : ℕ} (hn : n≠0) (hm : m≠0) (he : 2∣m)
    (div : m∣2*n) (zp : z.Prime) (z2 : z≠2) (zs : z∉simple n) :
    ∃ d : ℕ, 2≤d ∧ m=d*z^(m.factorization z)*∏ q∈children n m,q := by
  let A := m.primeFactors.erase z
  let C := children n m
  let F := fun p : ℕ => p^(m.factorization p)
  have sub : C ⊆ A := by
    intro p hp
    exact Finset.mem_erase.mpr ⟨fun eq => zs (eq ▸ child_simple hp),(Finset.mem_filter.mp hp).1⟩
  have sm : ∀ q∈C, F q=q := by
    intro q hq
    have hs := mem_simple (child_simple hq)
    have qq := (Nat.mem_primeFactors.mp hs.1).1
    have pos := qq.factorization_pos_of_dvd hm (child_dvd hq)
    have le := (Nat.factorization_le_iff_dvd hm (show 2*n≠0 by positivity)).mpr div q
    rw [Nat.factorization_mul (by decide) hn,Finsupp.add_apply,
      Nat.prime_two.factorization,Finsupp.single_eq_of_ne hs.2.1,
      hs.2.2,zero_add] at le
    have f1 : m.factorization q=1 := by omega
    simp [F,f1]
  have cut : ∏ q∈m.primeFactors,F q = F z *∏ q∈A,F q := by
    by_cases hz : z∈m.primeFactors
    · exact (Finset.mul_prod_erase _ _ hz).symm
    · have f0 := Nat.factorization_eq_zero_of_not_dvd
        (fun dd => hz (Nat.mem_primeFactors.mpr ⟨zp,dd,hm⟩))
      simp [A,F,f0,Finset.erase_eq_of_notMem hz]
  have cc : ∏ q∈C,F q = ∏ q∈C,q := Finset.prod_congr rfl sm
  refine ⟨∏ q∈A\C,F q,?_,?_⟩
  · have two : 2∈A\C := by
      apply Finset.mem_sdiff.mpr
      refine ⟨Finset.mem_erase.mpr ⟨Ne.symm z2,Nat.mem_primeFactors.mpr ⟨Nat.prime_two,he,hm⟩⟩,?_⟩
      exact fun hh => (mem_simple (child_simple hh)).2.1 rfl
    have ineq := Finset.single_le_prod' (f:=F) (s:=A\C) (fun p hp => by
      have mem := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hp).1).2
      exact Nat.one_le_pow _ _ (Nat.mem_primeFactors.mp mem).1.one_lt.le) two
    have pos := Nat.prime_two.factorization_pos_of_dvd hm he
    exact (show 2≤F 2 from by simpa [F] using
      (Nat.pow_le_pow_right (by decide : 0<2) (show 1≤m.factorization 2 by omega))).trans ineq
  · calc
      m=∏ q∈m.primeFactors,F q := Nat.prod_primeFactors_pow_factorization hm
      _=F z*((∏ q∈A\C,F q)*∏ q∈C,F q) := by rw [cut,Finset.prod_sdiff sub]
      _=_ := by rw [cc]; dsimp only [F,C]; ac_rfl

theorem child_lt {n p q : ℕ} (hp : p∈simple n) (hq : q∈children n (p+1)) : q<p := by
  have ps := mem_simple hp
  have qs := mem_simple (child_simple hq)
  have pp := (Nat.mem_primeFactors.mp ps.1).1
  have qp := (Nat.mem_primeFactors.mp qs.1).1
  obtain ⟨b,hb⟩ := pp.odd_of_ne_two ps.2.1
  obtain ⟨c,hc⟩ := qp.odd_of_ne_two qs.2.1
  have one := qp.one_lt
  obtain ⟨v,hv⟩ := child_dvd hq
  have lo : 2≤v := by
    rcases Nat.lt_or_ge v 2 with h|h
    · interval_cases v <;> simp_all; omega
    · exact h
  nlinarith only [hv,Nat.mul_le_mul_left q lo,one]

theorem node_mod {n p z : ℕ} (perf : ByUnitaryProduct n) (hs : seven⊆simple n)
    (hp : p∈simple n) (hz : 6<z) (s : Forest) (actual : s.value z=p)
    (one : s.value 1=1) : p%3=1 := by
  have mm := s.mod_contract z (by omega)
  rw [actual,one] at mm
  have prime := (Nat.mem_primeFactors.mp (mem_simple hp).1).1
  have large : 5<p := by
    by_contra! sm
    have same := Nat.ModEq.eq_of_lt_of_lt mm (by omega) (by omega)
    exact prime.ne_one same
  exact simple_mod_three perf hs hp (by omega) (by omega)

theorem simple_shift_dvd {n p : ℕ} (perf : ByUnitaryProduct n) (hp : p∈simple n) :
    p+1∣2*n := by
  have h := Finset.dvd_prod_of_mem (fun b=>1+b^(n.factorization b)) (mem_simple hp).1
  rw [perf.1,(mem_simple hp).2.2,pow_one] at h
  simpa [Nat.add_comm] using h

theorem simple_shift_even {n p : ℕ} (hp : p∈simple n) : 2∣p+1 := by
  have hs := mem_simple hp
  obtain ⟨b,hb⟩ := (Nat.mem_primeFactors.mp hs.1).1.odd_of_ne_two hs.2.1
  exact ⟨b+1,by omega⟩

end Erdos1052SeedFactors
#print axioms Erdos1052SeedFactors.split
#print axioms Erdos1052SeedFactors.child_lt
#print axioms Erdos1052SeedFactors.node_mod
