import H2DirectRows
import H2DirectForestBudget

/-! Conditional on the direct nonresidue branch of H2, construct the
primitive roots and their row factorizations inside the theorem. -/
namespace Erdos1052DirectBudget
open Erdos1052H2Supply Erdos1052H2Supply.Support Erdos1052SeedFactors
open Erdos1052SeedActual Erdos1052SeedRecursion Erdos1052H2SeedForest Erdos1052SeedCut

def layer (n w : ℕ) := w^(2^(n.factorization 2-1))+1

private theorem square_layer (x : ℕ) (odd : Odd x) :
    (x^2+1).factorization 2 = 1 ∧ ¬3967 ∣ x^2+1 := by
  constructor
  · obtain ⟨t, rfl⟩ := odd
    have eqn : (2*t+1)^2+1 = 4*(t*t+t)+2 := by ring
    rw [eqn]
    have pos := Nat.prime_two.factorization_pos_of_dvd (by omega : 4*(t*t+t)+2 ≠ 0)
      (by omega : 2 ∣ 4*(t*t+t)+2)
    have hi : ¬2 ≤ (4*(t*t+t)+2).factorization 2 := fun h =>
      (by omega : ¬4 ∣ 4*(t*t+t)+2)
        ((Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mpr h)
    omega
  · intro h
    let _ : Fact (Nat.Prime 3967) := ⟨by norm_num⟩
    have modEq := (ZMod.natCast_eq_zero_iff _ _).mpr h
    push_cast at modEq
    have bad := ZMod.mod_four_ne_three_of_sq_eq_neg_one (p := 3967)
      (eq_neg_of_add_eq_zero_left modEq)
    exact bad (by decide)

theorem layer_factors {n w z : ℕ} (perf : ByUnitaryProduct n)
    (sup : ∀ p, p ∈ ({3967,w,z} : Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (hw : 3967 < w) (hz : w < z) (seed : z=2^n.factorization 2+1)
    (ns : ¬IsSquare (w : ZMod z)) (donor : z ∣ w^n.factorization w+1)
    (total : ∑ p ∈ n.primeFactors \ inside n z, shiftWeight n z p = 2) :
    children n (layer n w) ⊆ children n (w^n.factorization w+1) ∧
    2*z*(∏ p ∈ children n (layer n w), p) = layer n w := by
  obtain ⟨wp,w2,wsq⟩ := (sup w).mp (by simp)
  obtain ⟨zp,_,_⟩ := (sup z).mp (by simp)
  have a2 : 2 ≤ n.factorization 2 := by
    by_contra! lo
    have u := Nat.pow_le_pow_right (by decide : 0 < 2) (show n.factorization 2 ≤ 1 by omega)
    rw [pow_one] at u
    omega
  obtain ⟨zd,vd⟩ := primitive_exponent zp seed a2 ns donor
  have rowpos : w^n.factorization w+1 ≠ 0 := by omega
  have layerpos : layer n w ≠ 0 := Nat.succ_ne_zero _
  constructor
  · intro p hp
    exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors (mem_simple (child_simple hp)).1,(child_dvd hp).trans vd,rowpos⟩,
      child_simple hp⟩
  · have wm := Nat.mem_primeFactors.mpr
      ⟨wp,(dvd_pow_self _ (by decide : 2 ≠ 0)).trans wsq,perf.2.ne'⟩
    have row := Finset.dvd_prod_of_mem (fun b => 1+b^n.factorization b) wm
    rw [perf.1, Nat.add_comm 1] at row
    have full := factor_divisor perf sup hw hz layerpos (vd.trans row)
    have square : layer n w = (w^(2^(n.factorization 2-2)))^2+1 := by
      unfold layer
      rw [←pow_mul, ←pow_succ, show n.factorization 2-2+1 = n.factorization 2-1 by omega]
    obtain ⟨two, noR⟩ := square_layer _ ((wp.odd_of_ne_two w2).pow)
    rw [←square] at two noR
    have noW : ¬w ∣ layer n w := by
      intro h
      have power := dvd_pow_self w (show 2^(n.factorization 2-1) ≠ 0 by positivity)
      exact wp.not_dvd_one ((Nat.dvd_add_right power).mp h)
    have one := (direct_saturation perf sup hw hz seed donor total).1
    have lo := zp.factorization_pos_of_dvd layerpos zd
    have hi := (Nat.factorization_le_iff_dvd layerpos rowpos).mpr vd z
    rw [one] at hi
    have lz : (layer n w).factorization z = 1 := by omega
    simpa only [two,lz,Nat.factorization_eq_zero_of_not_dvd noR,
      Nat.factorization_eq_zero_of_not_dvd noW,pow_one,pow_zero,mul_one] using full.symm

/-- The full integer inequality for a direct nonresidue candidate. Every set,
multiplicity, and cofactor on the two sides is computed from n, w and z. -/
theorem candidate_nonresidue {n w z : ℕ} (cand : n ∈ Erdos1052H2Audit.candidates)
    (sup : ∀ p, p ∈ ({3967,w,z} : Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (hw : 3967 < w) (hz : w < z) (seed : z=2^n.factorization 2+1)
    (ns : ¬IsSquare (w : ZMod z)) (donor : z ∣ w^n.factorization w+1)
    (total : ∑ p ∈ n.primeFactors \ inside n z, shiftWeight n z p = 2) :
    let ps := visits (kids n) (children n (layer n w))
    let j := ((ps.map (k w)).filter (· != 0)).length
    w^(2^(23+(ps.length-j)+((simpleVisits n z).length+(simpleVisits n 3967).length))) ≤
      1+2*z*(2^(ps.length+(ps.map (k 2)).sum)*3967^(ps.map (k 3967)).sum) := by
  have perf := (candidate_data cand).1
  obtain ⟨roots, root⟩ := layer_factors perf sup hw hz seed ns donor total
  apply candidate_primitive_gap cand sup hw hz roots _ root
  intro p hp
  have forward := forward_subset roots (List.mem_toFinset.mp hp)
  have ps := simpleVisits_subset n w (List.mem_toFinset.mpr forward)
  obtain ⟨wm,wr⟩ := repeated_data (r := w) perf sup (by simp)
  obtain ⟨zm,zr⟩ := repeated_data (r := z) perf sup (by simp)
  have outside : p ∉ inside n z := fun h =>
    simpleVisits_disjoint perf wm zm wr zr hz.ne forward (List.mem_toFinset.mp h)
  have noZ := (direct_saturation perf sup hw hz seed donor total).2 p ps outside
  simpa only [k, kids, noZ, pow_zero, mul_one] using
    factor_divisor perf sup hw hz (by omega : p+1 ≠ 0) (simple_shift_dvd perf ps)

private theorem binary_envelope {a z m B I : ℕ} (seed : z=2^a+1)
    (nodes : m+24 ≤ a) (bits : B+8 ≤ a) :
    1+2*z*(2^(m+B)*3967^I) ≤ 2^(3*a-30)*3967^I := by
  have pos : 1 ≤ 2^(m+B)*3967^I := Nat.mul_pos (by positivity) (by positivity)
  have large : 2 ≤ 2^a := by
    simpa using (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ a))
  have coeff : 1+2*z ≤ 2^(a+2) := by rw [seed, pow_add]; omega
  calc
    _ ≤ (1+2*z)*(2^(m+B)*3967^I) := by rw [Nat.add_mul,one_mul]; omega
    _ ≤ 2^(a+2)*(2^(m+B)*3967^I) := Nat.mul_le_mul_right _ coeff
    _ = 2^(a+2+(m+B))*3967^I := by rw [pow_add (2:ℕ) (a+2), Nat.mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))

private theorem candidate_base_floor {n w z : ℕ} (cand : n ∈ Erdos1052H2Audit.candidates)
    (sup : ∀ p, p ∈ ({3967,w,z} : Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (hw : 3967 < w) (hz : w < z) : 2^13 ≤ w := by
  obtain ⟨_,_,S,hS,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,gap,_⟩ := cand
  have eq : S = {3967,w,z} := Finset.ext fun p => (hS p).trans (sup p).symm
  subst S
  have card : 3 ≤ ({3967,w,z} : Finset ℕ).card := by simp [hw.ne, (hw.trans hz).ne, hz.ne]
  exact (by decide : 2^13 ≤ 15292).trans ((gap w (by simp) hw.ne').2.1 card)

/-- Integer lower bound on the actual 3967-valuation in the primitive forest,
expressed in terms of the numbers of simple vertices in all three forests. -/
theorem candidate_multiplicity_bound {n w z : ℕ} (cand : n ∈ Erdos1052H2Audit.candidates)
    (sup : ∀ p, p ∈ ({3967,w,z} : Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (hw : 3967 < w) (hz : w < z) (seed : z=2^n.factorization 2+1)
    (ns : ¬IsSquare (w : ZMod z)) (donor : z ∣ w^n.factorization w+1)
    (total : ∑ p ∈ n.primeFactors \ inside n z, shiftWeight n z p = 2) :
    let ps := visits (kids n) (children n (layer n w))
    let j := ((ps.map (k w)).filter (· != 0)).length
    13*2^(23+(ps.length-j)+((simpleVisits n z).length+(simpleVisits n 3967).length))+30 ≤
      3*n.factorization 2 + 12*(ps.map (k 3967)).sum := by
  let T := children n (layer n w)
  let ps := visits (kids n) T
  let E := 23+(ps.length-((ps.map (k w)).filter (· != 0)).length)+
    ((simpleVisits n z).length+(simpleVisits n 3967).length)
  let I := (ps.map (k 3967)).sum
  let a := n.factorization 2
  have rootSub := (layer_factors (candidate_data cand).1 sup hw hz seed ns donor total).1
  have nodes := candidate_length_budget cand sup hw hz rootSub
  have bits := candidate_binary_budget cand sup hw hz rootSub
  simp only [rows, List.length_append, List.map_append, List.sum_append] at nodes bits
  have m : ps.length+24 ≤ a := by dsimp [ps,T,a]; omega
  have B : (ps.map (k 2)).sum+8 ≤ a := by dsimp [ps,T,a]; omega
  have span := candidate_nonresidue cand sup hw hz seed ns donor total
  have estimate : (2:ℕ)^(13*2^E) ≤ 2^(3*a-30+12*I) := calc
    _ = (2^13)^(2^E) := by rw [pow_mul]
    _ ≤ w^(2^E) := Nat.pow_le_pow_left (candidate_base_floor cand sup hw hz) _
    _ ≤ _ := span
    _ ≤ 2^(3*a-30)*3967^I := binary_envelope seed m B
    _ ≤ 2^(3*a-30)*((2^12)^I) := Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (by decide : 3967 ≤ 2^12) _)
    _ = _ := by rw [pow_add, pow_mul]
  have h := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp estimate
  change 13*2^E+30 ≤ 3*a+12*I
  omega

end Erdos1052DirectBudget
