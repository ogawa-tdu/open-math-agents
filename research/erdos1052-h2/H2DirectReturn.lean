import H2SeedSpan
import H2ReturnRoot

namespace Erdos1052DirectBudget
open Erdos1052H2Supply Erdos1052H2Supply.Support Erdos1052SeedFactors
open Erdos1052SeedActual Erdos1052SeedRecursion Erdos1052H2SeedForest Erdos1052SeedCut

/-- Include the repeated 3967 row itself, as well as its simple descendants. -/
noncomputable def reverseMass (n r : ℕ) : ℕ :=
  (3967^n.factorization 3967+1).factorization r + ((simpleVisits n 3967).map (k r)).sum

private theorem list_product_bound (ps : List ℕ) (visit : ℕ → List ℕ) (c : ℕ → ℕ)
    (bound : ∀ p ∈ ps, p ≤ ((visit p).map c).prod) :
    ps.prod ≤ ((ps.flatMap visit).map c).prod := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simpa using Nat.mul_le_mul (bound p (by simp))
      (ih (fun q hq => bound q (List.mem_cons_of_mem _ hq)))

private theorem forest_product_bound {n : ℕ} {T S : Finset ℕ} (c : ℕ → ℕ)
    (inside : T ⊆ S) (split : ∀ p ∈ S, p ≤ c p*(∏ q ∈ kids n p,q))
    (child : ∀ p ∈ S, ∀ q ∈ kids n p, q ∈ S ∧ q < p) :
    (∏ p ∈ T,p) ≤ ((visits (kids n) T).map c).prod := by
  have walk (f p : ℕ) (mem : p ∈ S) (enough : p < f) :
      p ≤ ((occurrences (kids n) f p).map c).prod := by
    induction f generalizing p with
    | zero => omega
    | succ f ih =>
      have children := list_product_bound (kids n p).toList (occurrences (kids n) f) c
        (fun q hq => by
          have qdata := child _ mem _ (Finset.mem_toList.mp hq)
          exact ih q qdata.1 (by omega))
      rw [Finset.prod_toList] at children
      exact (split p mem).trans (Nat.mul_le_mul_left _ children)
  simpa only [visits, Finset.prod_toList] using
    list_product_bound T.toList (fun p => occurrences (kids n) (p+1) p) c
      (fun p hp => walk _ p (inside (Finset.mem_toList.mp hp)) (by omega))

private theorem row_product (ps : List ℕ) (w : ℕ) :
    (ps.map (fun p => 2^(k 2 p)*3967^(k 3967 p)*w^(k w p))).prod =
    2^(ps.map (k 2)).sum*3967^(ps.map (k 3967)).sum*w^(ps.map (k w)).sum := by
  induction ps with
  | nil => simp
  | cons p ps ih => simp [ih,pow_add]; ring

private theorem reverse_binary_cap {n : ℕ} (perf : ByUnitaryProduct n)
    (rm : 3967 ∈ n.primeFactors) (rr : 2 ≤ n.factorization 3967) :
    reverseMass n 2 ≤ n.factorization 2 + 1 := by
  let F := fun p : ℕ => (1+p^n.factorization p).factorization 2
  have sub : insert 3967 (inside n 3967) ⊆ n.primeFactors :=
    Finset.insert_subset rm (fun p hp => (mem_simple (simpleVisits_subset n 3967 hp)).1)
  have fresh : 3967 ∉ inside n 3967 := fun h => by
    have one := (mem_simple (simpleVisits_subset n 3967 h)).2.2
    omega
  have full := congrArg (fun m : ℕ => m.factorization 2) perf.1
  change (∏ p ∈ n.primeFactors, (1+p^n.factorization p)).factorization 2 = _ at full
  rw [Nat.factorization_prod (fun _ _ => by omega),Finsupp.finsetSum_apply,
    Nat.factorization_mul (by decide) perf.2.ne',Finsupp.add_apply,Nat.prime_two.factorization_self] at full
  have cap := Finset.sum_le_sum_of_subset (f := F) sub
  rw [Finset.sum_insert fresh] at cap
  have simpleRows : (∑ p ∈ inside n 3967, F p) = ∑ p ∈ inside n 3967, k 2 p := by
    apply Finset.sum_congr rfl
    intro p hp
    simp only [F,k,(mem_simple (simpleVisits_subset n 3967 hp)).2.2,pow_one,Nat.add_comm 1 p]
  rw [simpleRows,show (∑ p ∈ n.primeFactors,F p) = 1+n.factorization 2 from full] at cap
  simpa only [reverseMass,sum_distinct _ _ (simpleVisits_nodup perf rm rr), F, inside,
    Nat.add_comm 1] using cap

/-- Every unit of forward 3967-supply must be compensated by binary or w
supply in the complete reverse forest. -/
theorem candidate_return {n w z : ℕ} (cand : n ∈ Erdos1052H2Audit.candidates)
    (sup : ∀ p, p ∈ ({3967,w,z} : Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (hw : 3967 < w) (hz : w < z) (seed : z=2^n.factorization 2+1)
    (ns : ¬IsSquare (w : ZMod z)) (donor : z ∣ w^n.factorization w+1)
    (total : ∑ p ∈ n.primeFactors \ inside n z, shiftWeight n z p = 2) :
    let ps := visits (kids n) (children n (layer n w))
    3967^(ps.map (k 3967)).sum < 2^(n.factorization 2+1)*w^(reverseMass n w) := by
  let e := n.factorization 3967
  let N := 3967^e+1
  let rs := simpleVisits n 3967
  let ps := visits (kids n) (children n (layer n w))
  let I := (ps.map (k 3967)).sum
  let K := (rs.map (k 3967)).sum
  have perf := (candidate_data cand).1
  obtain ⟨rm,rr⟩ := repeated_data (r := 3967) perf sup (by simp)
  obtain ⟨zm,zr⟩ := repeated_data (r := z) perf sup (by simp)
  have zp := ((sup z).mp (by simp)).1
  have dis := simpleVisits_disjoint perf rm zm rr zr (hw.trans hz).ne
  have outside := (direct_saturation perf sup hw hz seed donor total).2
  have upper : (∏ p ∈ children n N,p) ≤
      2^(rs.map (k 2)).sum * 3967^K * w^(rs.map (k w)).sum := by
    rw [←row_product rs w]
    apply forest_product_bound _ (S := rs.toFinset) (roots_subset_visits n _)
    · intro p hp
      have sp := simpleVisits_subset n 3967 hp
      have noZ := outside p sp (fun h => dis (List.mem_toFinset.mp hp) (List.mem_toFinset.mp h))
      have eq := factor_divisor perf sup hw hz (by omega : p+1 ≠ 0) (simple_shift_dvd perf sp)
      simp only [noZ,pow_zero,mul_one] at eq
      exact (Nat.le_succ p).trans eq.le
    · intro p hp q hq
      exact ⟨visit_child hp hq, child_lt (simpleVisits_subset n 3967 hp) hq⟩
  have div := Finset.dvd_prod_of_mem (fun p => 1+p^n.factorization p) rm
  rw [perf.1, Nat.add_comm 1] at div
  have factor := factor_divisor perf sup hw hz (show N ≠ 0 from Nat.succ_ne_zero _) div
  have oddR : Odd e := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,odd,_⟩ := cand
    exact odd
  have noZ : ¬z ∣ N := by
    simpa only [N,Nat.add_comm 1] using Erdos1052FermatShallow.no_odd_source zp seed
      (by decide : 0 < 3967) (by omega : 1+3967 < z) oddR
  have noR : ¬3967 ∣ N := fun h =>
    (by decide : ¬3967 ∣ 1) ((Nat.dvd_add_right (dvd_pow_self 3967 (show e ≠ 0 from (lt_of_lt_of_le (by decide : 0 < 2) rr).ne'))).mp h)
  simp only [Nat.factorization_eq_zero_of_not_dvd noR,Nat.factorization_eq_zero_of_not_dvd noZ,
    pow_zero,mul_one] at factor
  have rbound : N ≤ 2^(reverseMass n 2)*w^(reverseMass n w)*3967^K := calc
    _ = _ := factor
    _ ≤ (2^(N.factorization 2)*w^(N.factorization w))*
      (2^(rs.map (k 2)).sum*3967^K*w^(rs.map (k w)).sum) := Nat.mul_le_mul_left _ upper
    _ = _ := by simp only [reverseMass,N,rs,pow_add]; ring
  have rootSub := (layer_factors perf sup hw hz seed ns donor total).1
  have cap := valuation_budget perf sup hw hz rootSub (by decide : 3967 ≠ 2)
  simp only [rows,List.map_append,List.sum_append] at cap
  have expBound : I+K ≤ e := by dsimp [I,K,ps,rs,e]; omega
  have binary := reverse_binary_cap perf rm rr
  apply Nat.lt_of_mul_lt_mul_right (a := 3967^K)
  calc
    3967^I*3967^K = 3967^(I+K) := (pow_add ..).symm
    _ ≤ 3967^e := Nat.pow_le_pow_right (by decide) expBound
    _ < N := Nat.lt_succ_self _
    _ ≤ _ := rbound
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) binary))


/-- The reverse valuation grows at least linearly in the number of available
rows, even after accounting for the initial repeated row. -/
theorem candidate_scaled_return {n w z : ℕ} (cand : n ∈ Erdos1052H2Audit.candidates)
    (sup : ∀ p, p ∈ ({3967,w,z} : Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (hw : 3967 < w) (hz : w < z) (seed : z=2^n.factorization 2+1)
    (wm : w%3=1) (zm : z%3=2)
    (ns : ¬IsSquare (w : ZMod z)) (donor : z ∣ w^n.factorization w+1)
    (total : ∑ p ∈ n.primeFactors \ inside n z, shiftWeight n z p = 2) :
    1300000*n.factorization 2*((simpleVisits n 3967).length+1) < reverseMass n w := by
  let a := n.factorization 2
  let ps := visits (kids n) (children n (layer n w))
  let I := (ps.map (k 3967)).sum
  let J := reverseMass n w
  let u := ps.length-((ps.map (k w)).filter (· != 0)).length
  let m := (simpleVisits n 3967).length
  have parms := Erdos1052H2Path.mixed_R_parameters cand sup zm
  have wrange := (Erdos1052H2Finite.survivor_range w parms.2.2.2.2.2).2
  have wcap : w ≤ 2^16 := wrange.trans (by decide)
  have ret := candidate_return cand sup hw hz seed ns donor total
  change 3967^I < 2^(a+1)*w^J at ret
  have logs : 11*I < a+1+16*J := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp <| calc
    (2:ℕ)^(11*I) = (2^11)^I := pow_mul ..
    _ ≤ 3967^I := Nat.pow_le_pow_left (by decide : 2^11 ≤ 3967) I
    _ < _ := ret
    _ ≤ 2^(a+1)*((2^16)^J) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left wcap _)
    _ = _ := by rw [pow_add (2:ℕ) (a+1),pow_mul]
  have bill := candidate_joint_growth cand sup hw hz seed ns donor total
  change 13*(2^(21+u+m)*n.factorization z)+30 ≤ 3*a+12*I at bill
  have mcap : m+1 ≤ 2^m := Nat.lt_two_pow_self (n := m)
  have powcap : 2^21*(m+1) ≤ 2^(21+u+m) := calc
    _ ≤ 2^21*2^m := Nat.mul_le_mul_left _ mcap
    _ = 2^(21+m) := (pow_add ..).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have lower := Nat.mul_le_mul powcap (candidate_seed_large cand sup hw hz seed wm zm)
  change 2^21*(m+1)*a ≤ _ at lower
  rw [Nat.mul_assoc] at lower
  have acap : a ≤ (m+1)*a := by rw [Nat.succ_mul]; omega
  change 1300000*a*(m+1) < J
  rw [Nat.mul_assoc, Nat.mul_comm a (m+1)]
  omega

private theorem list_sum_cap (xs : List ℕ) (b : ℕ) (h : ∀ x ∈ xs, x ≤ b) :
    xs.sum ≤ xs.length*b := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have tail := ih (fun t ht => h t (List.mem_cons_of_mem _ ht))
    simpa only [List.sum_cons,List.length_cons,Nat.succ_mul, Nat.add_comm b] using
      Nat.add_le_add (h x (by simp)) tail

/-- On a single actual row the w-valuation exceeds 1,300,000 times the
binary exponent of n. The repeated root is included explicitly. -/
theorem candidate_large_return_row {n w z : ℕ} (cand : n ∈ Erdos1052H2Audit.candidates)
    (sup : ∀ p, p ∈ ({3967,w,z} : Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (hw : 3967 < w) (hz : w < z) (seed : z=2^n.factorization 2+1)
    (wm : w%3=1) (zm : z%3=2)
    (ns : ¬IsSquare (w : ZMod z)) (donor : z ∣ w^n.factorization w+1)
    (total : ∑ p ∈ n.primeFactors \ inside n z, shiftWeight n z p = 2) :
    1300000*n.factorization 2 < (3967^n.factorization 3967+1).factorization w ∨
    ∃ q ∈ simpleVisits n 3967, 1300000*n.factorization 2 < k w q := by
  let b := 1300000*n.factorization 2
  let rs := simpleVisits n 3967
  have large := candidate_scaled_return cand sup hw hz seed wm zm ns donor total
  change b*(rs.length+1) < (3967^n.factorization 3967+1).factorization w+(rs.map (k w)).sum at large
  by_contra! bad
  have small := list_sum_cap (rs.map (k w)) b (fun t ht => by
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ht
    exact bad.2 q hq)
  rw [List.length_map] at small
  rw [Nat.mul_succ,Nat.mul_comm b rs.length] at large
  dsimp only [b] at large small
  omega

private theorem compare_seed_powers {a b c z w : ℕ} (ha : 0 < a) (hb : 0 < b)
    (zle : z ≤ 2^(2*a)) (wl : 2^13 < w) (exps : 2*c ≤ 13*b) : z^c < w^(b*a) := calc
  z^c ≤ (2^(2*a))^c := Nat.pow_le_pow_left zle c
  _ ≤ (2^13)^(b*a) := by
    rw [←pow_mul, ←pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    calc 2*a*c = (2*c)*a := by ac_rfl
         _ ≤ (13*b)*a := Nat.mul_le_mul_right a exps
         _ = _ := Nat.mul_assoc ..
  _ < _ := Nat.pow_lt_pow_left wl (Nat.mul_pos hb ha).ne'

/-- In every regular direct nonresidue candidate a simple prime in the
3967 forest both returns the large w-power and exceeds a fixed power of z. -/
theorem candidate_simple_return_witness {n w z : ℕ} (cand : n ∈ Erdos1052H2Audit.candidates)
    (sup : ∀ p, p ∈ ({3967,w,z} : Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (hw : 3967 < w) (hz : w < z) (seed : z=2^n.factorization 2+1)
    (wm : w%3=1) (zm : z%3=2)
    (ns : ¬IsSquare (w : ZMod z)) (donor : z ∣ w^n.factorization w+1)
    (total : ∑ p ∈ n.primeFactors \ inside n z, shiftWeight n z p = 2) :
    ∃ q ∈ simpleVisits n 3967, 1300000*n.factorization 2 < k w q ∧ z^8000000 < q := by
  have root := candidate_root_count_cap cand sup zm seed
  have allRoots := Finset.card_le_card (roots_subset_visits n (children n (3967^n.factorization 3967+1)))
  have count : (children n (3967^n.factorization 3967+1)).card ≤ (simpleVisits n 3967).length :=
    allRoots.trans (List.toFinset_card_le (simpleVisits n 3967))
  have lengths := candidate_length_budget cand sup hw hz (T := ∅) (Finset.empty_subset _)
  simp only [rows,List.length_append] at lengths
  have low : (3967^n.factorization 3967+1).factorization w ≤ 1300000*n.factorization 2 := by omega
  obtain ⟨q,hq,large⟩ := (candidate_large_return_row cand sup hw hz seed wm zm ns donor total).resolve_left low.not_gt
  refine ⟨q,hq,large,?_⟩
  have mem := (Erdos1052H2Path.mixed_R_parameters cand sup zm).2.2.2.2.2
  have wp := ((sup w).mp (by simp)).1
  let a := n.factorization 2
  have pos : 0<a := by
    by_contra! h
    have eq : n.factorization 2 = 0 := by dsimp [a] at h; omega
    rw [eq] at seed
    omega
  have zle : z ≤ 2^(2*a) := calc
    _ = 2^a+1 := seed
    _ ≤ 2^(a+1) := by rw [pow_succ]; have := Nat.two_pow_pos a; omega
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have wl : 2^13 < w := lt_of_lt_of_le (by decide : 2^13 < 15319)
    (Erdos1052H2Finite.survivor_range w mem).1
  have comparison := compare_seed_powers pos (by decide : 0 < 1300000) zle wl
    (by decide : 2*8000000 ≤ 13*1300000)
  have power := Nat.pow_lt_pow_right wp.one_lt large
  have divides : w^(k w q) ∣ q+1 := Nat.ordProj_dvd _ _
  have le := Nat.le_of_dvd (Nat.succ_pos q) divides
  change w^(1300000*a) < w^(k w q) at power
  omega

/-- Specialization retained for the six moving bases below 18439. -/
theorem candidate_small_base_witness {n w z : ℕ} (cand : n ∈ Erdos1052H2Audit.candidates)
    (sup : ∀ p, p ∈ ({3967,w,z} : Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (hw : 3967 < w) (hz : w < z) (seed : z=2^n.factorization 2+1)
    (wm : w%3=1) (zm : z%3=2)
    (ns : ¬IsSquare (w : ZMod z)) (donor : z ∣ w^n.factorization w+1)
    (total : ∑ p ∈ n.primeFactors \ inside n z, shiftWeight n z p = 2)
    (_small : w < 18439) :
    ∃ q ∈ simpleVisits n 3967, 1300000*n.factorization 2 < k w q ∧ z^8000000 < q :=
  candidate_simple_return_witness cand sup hw hz seed wm zm ns donor total

end Erdos1052DirectBudget
