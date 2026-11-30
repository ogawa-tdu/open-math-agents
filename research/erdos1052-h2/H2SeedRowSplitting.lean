import H2SeedForest

/-! Exterior supply lost when an odd factor is removed from the seed exponent. -/
namespace Erdos1052SeedRowSplitting
open Erdos1052H2Supply Erdos1052H2Supply.Support Erdos1052H2Audit
open Erdos1052SeedForest Erdos1052SeedFactors Erdos1052SeedRecursion
open Erdos1052SeedActual Erdos1052H2SeedForest

private noncomputable def rowForest (n z N : ℕ) : Forest :=
  roots (fun p => coef n z (p+1)) (k z) (kids n) (children n N)

private theorem row_valid {n z : ℕ} (c : n∈candidates) (zp : z.Prime)
    (hz : 6<z) (sq : z^2∣n) (N : ℕ) :
    (rowForest n z N).value z = ∏ p∈children n N,p ∧
    (rowForest n z N).compatible z := by
  obtain ⟨perf,sevenIn,_⟩ := candidate_data c
  have ns : z∉simple n := by
    intro mem
    have := (zp.pow_dvd_iff_le_factorization perf.2.ne').mp sq
    have := (mem_simple mem).2.2
    omega
  exact roots_valid (S:=simple n)
    (fun p hp => coef_spec perf.2.ne' (by omega : p+1≠0) (simple_shift_even hp)
      (simple_shift_dvd perf hp) zp (by omega) ns)
    (fun _ hp _ hq => ⟨child_simple hq,child_lt hp hq⟩)
    (fun _ hp _ hv ho => node_mod perf sevenIn hp hz _ hv ho)
    (children n N) (fun _ h => child_simple h)

private theorem root_product_dvd (n N : ℕ) : (∏ p∈children n N,p) ∣ N :=
  (Finset.prod_dvd_prod_of_subset _ _ id (Finset.filter_subset _ _)).trans (Nat.prod_primeFactors_dvd N)

private theorem row_weight_le {n z N : ℕ} (c : n∈candidates) (zp : z.Prime)
    (hz : 6<z) (sq : z^2∣n) (pos : 0<N) : z^(rowForest n z N).degree ≤ N := by
  let T := rowForest n z N
  have a := T.contract z (by omega)
  have b := T.value_pos 1 (by decide)
  have v := (row_valid c zp hz sq N).1
  change T.value z = _ at v
  have d := Nat.le_of_dvd pos (root_product_dvd n N)
  nlinarith only [a,b,v,d,Nat.mul_le_mul_right (z^T.degree) b]

private theorem row_weight_mul (n z : ℕ) {A B : ℕ} (ap : A≠0) (bp : B≠0) :
    (rowForest n z (A*B)).degree ≤ (rowForest n z A).degree + (rowForest n z B).degree := by
  classical
  let w := fun p => (unroll (fun q => coef n z (q+1)) (k z) (kids n) (p+1) p).degree
  have repr (N : ℕ) : (rowForest n z N).degree = ∑ p∈children n N,w p := by
    unfold rowForest roots
    rw [pack_degree,List.map_map]
    exact Finset.sum_map_toList _ _
  have sets : children n (A*B) = children n A ∪ children n B := by
    ext x
    simp only [children,Nat.primeFactors_mul ap bp,Finset.mem_filter,Finset.mem_union]
    tauto
  rw [repr,repr,repr,sets]
  have joint : (∑ p∈children n A ∪ children n B,w p) + (∑ p∈children n A ∩ children n B,w p) =
    (∑ p∈children n A,w p) + ∑ p∈children n B,w p := Finset.sum_union_inter
  omega

private theorem base_deficit {n z b : ℕ} (c : n∈candidates) (zp : z.Prime)
    (hz : 6<z) (res : z%3=2) (sq : z^2∣n) (bl : 2≤b) (eb : Even b) :
    (rowForest n z (z^b+1)).degree+2 ≤ b := by
  let N := z^b+1
  let P := ∏ p∈children n N,p
  obtain ⟨d,eq⟩ := root_product_dvd n N
  change N=P*d at eq
  have evenN : 2∣N := by
    have oddPower : Odd (z^b) := (zp.odd_of_ne_two (by omega : z≠2)).pow
    obtain ⟨v,hv⟩ := oddPower
    exact ⟨v+1,by dsimp [N]; omega⟩
  have notP : ¬2∣P := by
    intro div
    obtain ⟨p,hp,hit⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff _).mp div
    exact (mem_simple (child_simple hp)).2.1
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_two
        (Nat.prime_of_mem_primeFactors (mem_simple (child_simple hp)).1)).mp hit).symm
  rw [eq] at evenN
  have ed := (Nat.prime_two.dvd_mul.mp evenN).resolve_left notP
  have dp : d≠0 := by intro zero; simp [zero,N] at eq
  have valid := row_valid c zp hz sq N
  apply Forest.outside_two_of_value _ z d b (by omega) res bl eb (by omega) valid.2
  rw [valid.1,Nat.mul_comm]
  exact eq.symm

private theorem split_cost {n z u q : ℕ} (c : n∈candidates) (zp : z.Prime)
    (hz : 6<z) (sq : z^2∣n) (up : 0<u) (ql : 1<q) (qo : Odd q) :
    (rowForest n z (z^(u*q)+1)).degree+u+1 ≤ (rowForest n z (z^u+1)).degree+u*q := by
  obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q≠0)
  have div : z^u+1 ∣ z^(u*(v+1))+1 := by
    rw [pow_mul]
    simpa using qo.nat_add_dvd_pow_add_pow (z^u) 1
  obtain ⟨Q,eq⟩ := div
  have Qp : 0<Q := by by_contra! bad; simp [show Q=0 by omega] at eq
  have xp : 1<z^(u*v) := one_lt_pow₀ (by omega) (by positivity)
  have eq' := eq
  rw [Nat.mul_succ,pow_add] at eq'
  have small : Q<z^(u*v) := by
    by_contra! bad
    have := Nat.mul_le_mul_left (z^u+1) bad
    nlinarith only [eq',this,xp]
  have power := (row_weight_le c zp hz sq Qp).trans_lt small
  have bound : (rowForest n z Q).degree < u*v := by
    by_contra! bad
    exact power.not_ge (Nat.pow_le_pow_right zp.pos bad)
  rw [eq]
  have := row_weight_mul n z (by omega : z^u+1≠0) Qp.ne'
  rw [Nat.mul_succ]
  omega

/-- The distinct simple vertices in a row contribute at most their weight
counted with multiplicity in the recursive traversal. -/
private theorem distinct_le (l : List ℕ) (f : ℕ → ℕ) :
    ∑ p∈l.toFinset,f p ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons p l ih =>
    simp only [List.toFinset_cons,List.map_cons,List.sum_cons]
    by_cases mem : p∈l.toFinset
    · rw [Finset.insert_eq_of_mem mem]; omega
    · rw [Finset.sum_insert mem]; omega

/-- Each nontrivial odd factor in any ordered factorization of the exponent
costs a distinct unit of exterior supply, including repeated factors. -/
theorem exterior_factor_count {n z b : ℕ} (c : n∈candidates) (zp : z.Prime)
    (hz : 6<z) (res : z%3=2) (sq : z^2∣n) (bl : 2≤b) (eb : Even b)
    (factors : List ℕ) (good : ∀ q∈factors, 1<q ∧ Odd q)
    (eq : n.factorization z=b*factors.prod) :
    (∑ p∈inside n z,k z p)+2+factors.length ≤ n.factorization z := by
  have cost (L : List ℕ) (ok : ∀ q∈L, 1<q ∧ Odd q) :
      (rowForest n z (z^(b*L.prod)+1)).degree+2+L.length ≤ b*L.prod := by
    induction L with
    | nil => simpa using base_deficit c zp hz res sq bl eb
    | cons q tail ih =>
      have hq := ok q (by simp)
      have rest := ih (fun r hr => ok r (by simp [hr]))
      have positive : 0<tail.prod := by
        by_contra! bad
        have zero : (0:ℕ)∈tail := List.prod_eq_zero_iff.mp (by omega)
        have := (ok 0 (List.mem_cons_of_mem q zero)).1
        omega
      have step := split_cost c zp hz sq (Nat.mul_pos (by omega : 0<b) positive) hq.1 hq.2
      simp only [List.prod_cons,List.length_cons]
      rw [show b*(q*tail.prod)=b*tail.prod*q by ring]
      omega
  have result := cost factors good
  rw [←eq] at result
  have deg : (rowForest n z (z^(n.factorization z)+1)).degree =
      ((simpleVisits n z).map (k z)).sum := roots_degree _ _ _ _
  rw [deg] at result
  have sub := distinct_le (simpleVisits n z) (k z)
  change (∑ p∈(simpleVisits n z).toFinset,k z p)+2+factors.length ≤ _
  omega

/-- At the minimum exterior supply H=2 the seed exponent is a pure power
of two for every exceptional seed in the public H2 candidate set. -/
theorem exterior_two_forces_power_of_two {n z : ℕ} (c : n∈candidates)
    (zp : z.Prime) (z2 : z≠2) (sq : z^2∣n) (res : z%3=2)
    (two : (∑ p∈inside n z,k z p)+2=n.factorization z) :
    ∃ j : ℕ, n.factorization z=2^j := by
  obtain ⟨hz,gl,eg⟩ := (candidate_data c).2.2.2 z zp z2 sq res
  obtain ⟨j,h,ho,eq⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : n.factorization z≠0)
  cases j with
  | zero =>
    simp only [pow_zero,one_mul] at eq
    obtain ⟨i,hi⟩ := eg
    obtain ⟨t,ht⟩ := ho
    omega
  | succ j =>
    have bpos : 0<(2:ℕ)^j := by positivity
    have evenB : Even ((2:ℕ)^(j+1)) := ⟨2^j,by rw [pow_succ]; omega⟩
    by_cases h1 : h=1
    · exact ⟨j+1,by simpa [h1] using eq⟩
    · have hl : 1<h := by obtain ⟨v,hv⟩ := ho; omega
      have r := exterior_factor_count c zp hz res sq (by rw [pow_succ]; omega) evenB [h]
        (fun q hq => by simp only [List.mem_singleton] at hq; subst q; exact ⟨hl,ho⟩)
        (by simpa using eq)
      simp only [List.length_cons,List.length_nil] at r
      omega

end Erdos1052SeedRowSplitting
