import H2DirectNonresidue

/-! Apply the exponent-gap argument also to the seed tree. Evaluating the
same forest at 1 bounds its coefficient budget in terms of the exterior
valuation. This gives a seed-size estimate without ordered donor cuts. -/
namespace Erdos1052SeedForest.Forest

def nodeCount : Forest → ℕ
  | .unit => 0
  | .join l r => l.nodeCount + r.nodeCount
  | .node _ _ l => l.nodeCount + 1

private theorem marks_le_nodes (s : Forest) : s.marks.length ≤ s.nodeCount := by
  induction s with
  | unit => rfl
  | join l r hl hr => simpa [marks,nodeCount] using Nat.add_le_add hl hr
  | node c k l hl => by_cases hk : k = 0 <;> simp [marks,nodeCount,hk] <;> omega

private theorem budget_at_one (s : Forest) : s.coeffBudget ≤ 4^s.nodeCount*s.value 1 := by
  induction s with
  | unit => decide
  | join l r hl hr => simpa only [coeffBudget,nodeCount,value,pow_add,mul_mul_mul_comm] using Nat.mul_le_mul hl hr
  | node c k s ih =>
    have pos : 1 ≤ 4^s.nodeCount := Nat.pow_pos (by decide)
    have v := value_pos 1 (by decide) s
    have large : 2 ≤ (c+2)*s.value 1 := by nlinarith only [v, Nat.mul_le_mul_left (c+2) v]
    simp only [coeffBudget,nodeCount,value,one_pow,mul_one,pow_succ]
    calc
      _ ≤ (c+2)*(4^s.nodeCount*s.value 1)+4^s.nodeCount :=
        Nat.add_le_add (Nat.mul_le_mul_left _ ih) pos
      _ = 4^s.nodeCount*((c+2)*s.value 1+1) := by ring
      _ ≤ 4^s.nodeCount*(4*((c+2)*s.value 1-1)) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring

theorem exterior_two_span (s : Forest) {a z g C : ℕ} (seed : z=2^a+1)
    (cost : s.nodeCount+1 ≤ a) (root : 2*C*s.value z=z^g+1)
    (mass : s.degree+2=g) : g ≤ 4*2^s.nodeCount := by
  have zpos : 1 ≤ z := by rw [seed]; exact Nat.le_add_left 1 _
  have lower := Nat.mul_le_mul_left (2*C) (contract s z zpos)
  rw [←Nat.mul_assoc,root,←mass,pow_add] at lower
  have power : 1 ≤ z^s.degree := Nat.pow_pos zpos
  have flat : 2*C*s.value 1 ≤ z^2+1 := by
    apply Nat.le_of_mul_le_mul_right (c := z^s.degree) _ power
    rw [Nat.add_mul,one_mul]
    nlinarith only [lower,power]
  let P := 4^s.nodeCount
  have size : 2*C*s.coeffBudget ≤ P*(z^2+1) := calc
    _ ≤ 2*C*(P*s.value 1) := Nat.mul_le_mul_left _ (budget_at_one s)
    _ = P*(2*C*s.value 1) := by ring
    _ ≤ P*(z^2+1) := Nat.mul_le_mul_left _ flat
  have dyad : 2^(s.nodeCount+1) ≤ z :=
    (Nat.pow_le_pow_right (by decide) cost).trans (by omega)
  have cap : 4*P ≤ z^2 := by
    calc
      4*P = (2^(s.nodeCount+1))^2 := by
        change 4*4^s.nodeCount = _
        rw [pow_succ (2:ℕ) s.nodeCount, mul_pow, ←pow_mul, Nat.mul_comm s.nodeCount 2, pow_mul]
        exact Nat.mul_comm _ _
      _ ≤ z^2 := Nat.pow_le_pow_left dyad 2
  have pp : 1 ≤ P := Nat.pow_pos (by decide)
  have zz : 1 ≤ z^2 := Nat.pow_pos zpos
  have half : 1+2*C*s.coeffBudget ≤ z^4 := calc
    _ ≤ 1+P*(z^2+1) := Nat.add_le_add_left size _
    _ ≤ (4*P)*z^2 := by nlinarith only [pp, Nat.mul_le_mul_left P zz]
    _ ≤ z^2*z^2 := Nat.mul_le_mul_right _ cap
    _ = _ := by ring
  have span := s.marked_power_bound (M := 1) zpos (by decide) (by simpa using root)
  have h : z^g ≤ z^(4*2^s.nodeCount) := calc
    _ ≤ (z^4)^(2^s.marks.length) := span.trans (Nat.pow_le_pow_left half _)
    _ ≤ (z^4)^(2^s.nodeCount) := Nat.pow_le_pow_right (Nat.pow_pos zpos)
      (Nat.pow_le_pow_right (by decide) (marks_le_nodes s))
    _ = _ := (pow_mul ..).symm
  exact (Nat.pow_le_pow_iff_right (by rw [seed]; have := Nat.pow_pos (n := a) (by decide : 0 < 2); omega)).mp h

end Erdos1052SeedForest.Forest

namespace Erdos1052SeedRecursion
open Erdos1052SeedForest

private theorem pack_visited (ps : List ℕ) (build : ℕ → Forest) (visit : ℕ → List ℕ)
    (h : ∀ p, (build p).nodeCount = (visit p).length) :
    (pack (ps.map build)).nodeCount = (ps.flatMap visit).length := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [pack,Forest.nodeCount,h,ih]

private theorem unroll_count (c k : ℕ → ℕ) (kids : ℕ → Finset ℕ) (fuel p : ℕ) :
    (unroll c k kids fuel p).nodeCount = (occurrences kids fuel p).length := by
  induction fuel generalizing p with
  | zero => rfl
  | succ f ih =>
    simp only [unroll,Forest.nodeCount,occurrences,List.length_cons]
    rw [pack_visited _ _ _ ih]

theorem roots_count (c k : ℕ → ℕ) (kids : ℕ → Finset ℕ) (T : Finset ℕ) :
    (roots c k kids T).nodeCount = (visits kids T).length :=
  pack_visited _ _ _ (fun p => unroll_count c k kids (p+1) p)

end Erdos1052SeedRecursion

namespace Erdos1052DirectBudget
open Erdos1052SeedForest Erdos1052SeedRecursion Erdos1052SeedActual Erdos1052H2SeedForest
open Erdos1052SeedCut Erdos1052SeedFactors Erdos1052H2Supply Erdos1052H2Supply.Support

/-- The exponent of the Fermat seed is bounded using only the number
of simple rows visited in its own forest. -/
theorem candidate_seed_span {n w z : ℕ} (cand : n ∈ Erdos1052H2Audit.candidates)
    (sup : ∀ p, p ∈ ({3967,w,z} : Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (hw : 3967 < w) (hz : w < z) (seed : z=2^n.factorization 2+1)
    (total : ∑ p ∈ n.primeFactors \ inside n z, shiftWeight n z p = 2) :
    n.factorization z ≤ 4*2^(simpleVisits n z).length := by
  obtain ⟨perf,sevenIn,_⟩ := candidate_data cand
  obtain ⟨zp,z2,_⟩ := (sup z).mp (by simp)
  obtain ⟨zm,zr⟩ := repeated_data (r := z) perf sup (by simp)
  obtain ⟨⟨C, even⟩,_,_,root⟩ := actual_eqn_even perf sevenIn (by omega) zp zr
  rw [even] at root
  have count : (whole n z).nodeCount = (simpleVisits n z).length := roots_count ..
  have budget := candidate_length_budget cand sup hw hz (T := ∅) (Finset.empty_subset _)
  simp only [rows,List.length_append] at budget
  have sub : inside n z ⊆ n.primeFactors := fun p h => (mem_simple (simpleVisits_subset n z h)).1
  have internal : (∑ p ∈ inside n z,shiftWeight n z p) = ∑ p ∈ inside n z,k z p := by
    apply Finset.sum_congr rfl
    intro p h
    simp only [shiftWeight,k,(mem_simple (simpleVisits_subset n z h)).2.2,pow_one,Nat.add_comm 1 p]
  have val := Finset.sum_sdiff sub (f := shiftWeight n z)
  rw [total,internal,show (∑ p ∈ n.primeFactors,shiftWeight n z p)=n.factorization z from
    valuation_sum perf z2] at val
  have mass : (whole n z).degree + 2 = n.factorization z := by
    rw [show (whole n z).degree = ((simpleVisits n z).map (k z)).sum from roots_degree ..,
      sum_distinct _ _ (simpleVisits_nodup perf zm zr)]
    simpa only [inside,Nat.add_comm 2] using val
  rw [←count]
  exact (whole n z).exterior_two_span seed (by omega) root mass

private theorem candidate_seed_large {n w z : ℕ} (cand : n ∈ Erdos1052H2Audit.candidates)
    (sup : ∀ p, p ∈ ({3967,w,z} : Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (hw : 3967 < w) (hz : w < z) (seed : z=2^n.factorization 2+1)
    (wm : w%3=1) (zm : z%3=2) : n.factorization 2 ≤ n.factorization z := by
  obtain ⟨zp,z2,zsq⟩ := (sup z).mp (by simp)
  obtain ⟨perf,sevenIn,_,data⟩ := candidate_data cand
  obtain ⟨_,glo,ge⟩ := data z zp z2 zsq zm
  have an : n.factorization 2 ≠ 0 := by intro e; rw [e] at seed; exact z2 (by simpa using seed)
  obtain ⟨t,atpow⟩ := Nat.pow_of_pow_add_prime (by decide : 1 < 2) an (seed ▸ zp)
  obtain ⟨h,m,mo,expo⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : n.factorization z ≠ 0)
  have hh : 1 ≤ h := by
    by_contra! h0
    have eq : h=0 := by omega
    rw [eq,pow_zero,one_mul] at expo
    obtain ⟨u,hu⟩ := mo
    obtain ⟨v,hv⟩ := ge
    omega
  have div := Erdos1052FermatPrimeGrowth.binary_divides_seed_exponent perf sup wm sevenIn
    (by omega : 19<z) (seed.trans (by rw [atpow])) hh mo expo
  exact atpow ▸ Nat.le_of_dvd (by omega) div

/-- Keeping the reverse-row count shows the growing binary cost of a
larger reverse forest, with every term defined by the candidate itself. -/
theorem candidate_joint_growth {n w z : ℕ} (cand : n ∈ Erdos1052H2Audit.candidates)
    (sup : ∀ p, p ∈ ({3967,w,z} : Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (hw : 3967 < w) (hz : w < z) (seed : z=2^n.factorization 2+1)
    (ns : ¬IsSquare (w : ZMod z))
    (donor : z ∣ w^n.factorization w+1)
    (total : ∑ p ∈ n.primeFactors \ inside n z, shiftWeight n z p = 2) :
    let ps := visits (kids n) (children n (layer n w))
    let u := ps.length-((ps.map (k w)).filter (· != 0)).length
    13*(2^(21+u+(simpleVisits n 3967).length)*n.factorization z)+30 ≤
      3*n.factorization 2+12*(ps.map (k 3967)).sum := by
  let ps := visits (kids n) (children n (layer n w))
  let u := ps.length-((ps.map (k w)).filter (· != 0)).length
  let mz := (simpleVisits n z).length
  let mr := (simpleVisits n 3967).length
  have count := candidate_seed_span cand sup hw hz seed total
  have lower := Nat.mul_le_mul_left (2^(21+u+mr)) count
  have powers : 2^(21+u+mr)*(4*2^mz) = 2^(23+u+(mz+mr)) := by
    change 2^(21+u+mr)*(2^2*2^mz) = _
    rw [←pow_add, ←pow_add]
    congr 1
    omega
  change _ ≤ 2^(21+u+mr)*(4*2^mz) at lower
  rw [powers] at lower
  exact (Nat.add_le_add_right (Nat.mul_le_mul_left 13 lower) 30).trans
    (candidate_multiplicity_bound cand sup hw hz seed ns donor total)

/-- Every regular direct nonresidue candidate consumes more than two million
times a copies of 3967 among the actual rows of its primitive w forest. -/
theorem candidate_two_million {n w z : ℕ} (cand : n ∈ Erdos1052H2Audit.candidates)
    (sup : ∀ p, p ∈ ({3967,w,z} : Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (hw : 3967 < w) (hz : w < z) (seed : z=2^n.factorization 2+1)
    (wm : w%3=1) (zm : z%3=2) (ns : ¬IsSquare (w : ZMod z))
    (donor : z ∣ w^n.factorization w+1)
    (total : ∑ p ∈ n.primeFactors \ inside n z, shiftWeight n z p = 2) :
    2000000*n.factorization 2 < ((visits (kids n) (children n (layer n w))).map (k 3967)).sum := by
  let ps := visits (kids n) (children n (layer n w))
  let u := ps.length-((ps.map (k w)).filter (· != 0)).length
  let mr := (simpleVisits n 3967).length
  have bill := candidate_joint_growth cand sup hw hz seed ns donor total
  change 13*(2^(21+u+mr)*n.factorization z)+30 ≤ 3*n.factorization 2+12*(ps.map (k 3967)).sum at bill
  have scale := Nat.pow_le_pow_right (by decide : 0 < 2) (show 21 ≤ 21+u+mr by omega)
  have lo := Nat.mul_le_mul scale (candidate_seed_large cand sup hw hz seed wm zm)
  change 2000000*n.factorization 2 < (ps.map (k 3967)).sum
  omega

/-- Uniform exclusion of the whole range v_3967(n) ≤ 2,000,000 v_2(n)
in the regular direct nonresidue case. -/
theorem candidate_repeater_exponent {n w z : ℕ} (cand : n ∈ Erdos1052H2Audit.candidates)
    (sup : ∀ p, p ∈ ({3967,w,z} : Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (hw : 3967 < w) (hz : w < z) (seed : z=2^n.factorization 2+1)
    (wm : w%3=1) (zm : z%3=2) (ns : ¬IsSquare (w : ZMod z))
    (donor : z ∣ w^n.factorization w+1)
    (total : ∑ p ∈ n.primeFactors \ inside n z, shiftWeight n z p = 2) :
    2000000*n.factorization 2 < n.factorization 3967 := by
  have I := candidate_two_million cand sup hw hz seed wm zm ns donor total
  have rootSub := (layer_factors (candidate_data cand).1 sup hw hz seed ns donor total).1
  have cap := valuation_budget (candidate_data cand).1 sup hw hz rootSub (by decide : 3967 ≠ 2)
  simp only [rows,List.map_append,List.sum_append] at cap
  omega

end Erdos1052DirectBudget
