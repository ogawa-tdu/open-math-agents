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
    unfold rowForest Erdos1052SeedRecursion.roots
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

/-- The alternating quotient at an odd exponent is one modulo x-1.
Keep that cofactor in its integral form to avoid modular cancellation at 2. -/
private theorem odd_quotient {x q : ℕ} (pos : 0<x) (odd : Odd q) :
    ∃ S : ℕ, x^q+1=(x+1)*(1+(x-1)*S) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  obtain ⟨t,rfl⟩ := odd
  simp only [Nat.succ_sub_one]
  induction t with
  | zero => exact ⟨0,by simp⟩
  | succ t ih =>
    obtain ⟨S,hS⟩ := ih
    refine ⟨S+(a+1)^(2*t+1),?_⟩
    rw [show 2*(t+1)+1=(2*t+1)+2 by omega,pow_add]
    nlinarith only [hS]

private theorem component_deficit {n z Q t : ℕ} (c : n∈candidates) (zp : z.Prime)
    (hz : 6<z) (sq : z^2∣n) (res : z%3=2) (qp : 0<Q) (small : Q<z^t)
    (one : Q ≡ 1 [MOD z-1]) (te : Even t) :
    (rowForest n z Q).degree+2≤t := by
  let T := rowForest n z Q
  have valid := row_valid c zp hz sq Q
  obtain ⟨d,eq⟩ := root_product_dvd n Q
  rw [←valid.1] at eq
  change Q=T.value z*d at eq
  have dp : 0<d := by by_contra! bad; simp [show d=0 by omega] at eq; omega
  have deglt : T.degree<t := by
    by_contra! bad
    exact small.not_ge ((Nat.pow_le_pow_right zp.pos bad).trans (row_weight_le c zp hz sq qp))
  by_contra! bad
  change t<T.degree+2 at bad
  have near : t=T.degree+1 := by omega
  rw [near,pow_succ] at small
  have atOne := T.value_pos 1 (by decide)
  have zpos : 0<z^T.degree := pow_pos zp.pos _
  have loss := Nat.mul_le_mul_right d (T.contract z (by omega))
  have top : T.value 1*d < z := by
    by_contra! high
    have lower := Nat.mul_le_mul_left (z^T.degree) high
    nlinarith only [eq,small,loss,lower]
  have congr := ((T.mod_contract z (by omega)).mul_right d).symm
  rw [←eq] at congr
  have flat := Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.sub (show 1≤T.value 1*d by
    exact one_le_mul_of_one_le_of_one_le atOne dp) (by decide : 1≤1) (congr.trans one)
    (Nat.ModEq.refl 1)) (by omega) (by omega)
  have unit : T.value 1=1 := by nlinarith only [flat,atOne,dp,Nat.sub_add_cancel
    (one_le_mul_of_one_le_of_one_le atOne dp),Nat.le_mul_of_pos_right (T.value 1) dp]
  obtain ⟨_,⟨v,hv⟩⟩ := T.one_degree_even z res valid.2 unit
  obtain ⟨w,hw⟩ := te
  omega

private theorem split_cost {n z u q : ℕ} (c : n∈candidates) (zp : z.Prime)
    (hz : 6<z) (sq : z^2∣n) (res : z%3=2) (up : 0<u) (ql : 1<q) (qo : Odd q) :
    (rowForest n z (z^(u*q)+1)).degree+u+2 ≤ (rowForest n z (z^u+1)).degree+u*q := by
  obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q≠0)
  obtain ⟨S,hS⟩ := odd_quotient (pow_pos zp.pos u) qo
  let Q := 1+(z^u-1)*S
  have eq : z^(u*(v+1))+1=(z^u+1)*Q := by simpa only [pow_mul,Q] using hS
  have Qp : 0<Q := by by_contra! bad; simp [show Q=0 by omega] at eq
  have xp : 1<z^(u*v) := one_lt_pow₀ (by omega) (Nat.mul_ne_zero up.ne' (by omega : v≠0))
  have eq' := eq
  rw [Nat.mul_succ,pow_add] at eq'
  have small : Q<z^(u*v) := by
    by_contra! bad
    have := Nat.mul_le_mul_left (z^u+1) bad
    nlinarith only [eq',this,xp]
  have zmod : z ≡ 1 [MOD z-1] := by
    change z%(z-1)=1%(z-1)
    exact (congrArg (fun n : ℕ => n%(z-1)) (show z=(z-1)+1 by omega)).trans (Nat.add_mod_left _ _)
  have base : z^u ≡ 1 [MOD z-1] := by simpa only [one_pow] using zmod.pow u
  have zero := Nat.ModEq.sub (Nat.one_le_pow u z zp.pos) (by decide : 1≤1) base (Nat.ModEq.refl 1)
  have residue : Q ≡ 1 [MOD z-1] := by simpa [Q] using (zero.mul_right S).add_left 1
  obtain ⟨a,ha⟩ := qo
  have ev : Even (u*v) := ⟨u*a,by rw [show v=a+a by omega,Nat.mul_add]⟩
  have bound := component_deficit c zp hz sq res Qp small residue ev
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
costs at least two units of exterior supply, including repeated factors. -/
theorem exterior_factor_count {n z b : ℕ} (c : n∈candidates) (zp : z.Prime)
    (hz : 6<z) (res : z%3=2) (sq : z^2∣n) (bl : 2≤b) (eb : Even b)
    (factors : List ℕ) (good : ∀ q∈factors, 1<q ∧ Odd q)
    (eq : n.factorization z=b*factors.prod) :
    (∑ p∈inside n z,k z p)+2+2*factors.length ≤ n.factorization z := by
  have cost (L : List ℕ) (ok : ∀ q∈L, 1<q ∧ Odd q) :
      (rowForest n z (z^(b*L.prod)+1)).degree+2+2*L.length ≤ b*L.prod := by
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
      have step := split_cost c zp hz sq res (Nat.mul_pos (by omega : 0<b) positive) hq.1 hq.2
      simp only [List.prod_cons,List.length_cons]
      rw [show b*(q*tail.prod)=b*tail.prod*q by ring]
      omega
  have result := cost factors good
  rw [←eq] at result
  have deg : (rowForest n z (z^(n.factorization z)+1)).degree =
      ((simpleVisits n z).map (k z)).sum := roots_degree _ _ _ _
  rw [deg] at result
  have sub := distinct_le (simpleVisits n z) (k z)
  change (∑ p∈(simpleVisits n z).toFinset,k z p)+2+2*factors.length ≤ _
  omega

/-- At exterior supply two or three the seed exponent is a pure power
of two for every exceptional seed in the public H2 candidate set. -/
theorem exterior_lt_four_forces_power_of_two {n z : ℕ} (c : n∈candidates)
    (zp : z.Prime) (z2 : z≠2) (sq : z^2∣n) (res : z%3=2)
    (few : n.factorization z < (∑ p∈inside n z,k z p)+4) :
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


/-! Exact abundance windows for the five-base fixed branch. -/

def compulsoryGroups : List (List ℕ) :=
  [[3,5,19,607,19423], [7,223], [8191,16381], [7933,63463]]

private def shiftedProduct (L : List ℕ) := (L.map (·+1)).prod

/-- The selected groups are inside. The other groups and 31 are outside.
Both comparisons allow equality, so this is a relaxation. -/
def fitsGain (Z T : ℕ) (groups : List (List ℕ)) : Bool :=
  let I := groups.flatten
  let F := 31 :: compulsoryGroups.flatten
  decide (shiftedProduct I * Z ≤ T * I.prod ∧
    T * I.prod * shiftedProduct F ≤ 2 * Z * shiftedProduct I * F.prod)

private def gainBases : List ℕ := [20809,21031,22531,23011,24391]

private def gainTest (h w i j B : ℕ) : Bool :=
  let Z := 65537^h
  let T := 2^B * 3967^i * w^j
  if Z ≤ T ∧ T ≤ 2*Z then !(compulsoryGroups.sublists.any (fitsGain Z T))
  else true

set_option maxRecDepth 32000 in
set_option maxHeartbeats 24000000 in
private theorem gain_table :
    ([2,3,4] : List ℕ).all (fun h => gainBases.all (fun w =>
    (List.range 6).all (fun i => (List.range 6).all (fun j =>
    (List.range 66).all (fun B => gainTest h w i j B))))) = true := by decide +kernel

/-- The fixed-layer cancellation identity cannot fit any of the 16 compulsory
group patterns at exterior exponent 2, 3 or 4. The three smooth exponents
are unrestricted natural numbers. -/
theorem fixed_exterior_gain_gap {h w i j B : ℕ} {G : List (List ℕ)}
    (hh : h ∈ ([2,3,4] : List ℕ)) (hw : w ∈ ([20809,21031,22531,23011,24391] : List ℕ))
    (hg : G∈compulsoryGroups.sublists)
    (lower : 65537^h ≤ 2^B*3967^i*w^j)
    (upper : 2^B*3967^i*w^j ≤ 2*65537^h) :
    fitsGain (65537^h) (2^B*3967^i*w^j) G = false := by
  have h4 : h≤4 := by simp only [List.mem_cons,List.mem_singleton] at hh; omega
  have wl : 3967≤w := by simp only [List.mem_cons,List.mem_singleton] at hw; omega
  have lim := Nat.pow_le_pow_right (by decide : 0<65537) h4
  have cap : 2^B*3967^i*w^j ≤ 2*65537^4 := upper.trans (Nat.mul_le_mul_left 2 lim)
  have wp : 0<w^j := pow_pos (by omega) _
  have rp : 0<(3967:ℕ)^i := by positivity
  have bp : 0<(2:ℕ)^B := by positivity
  have bsmall : B<66 := by
    by_contra! bad
    have powB := Nat.pow_le_pow_right (by decide : 0<2) bad
    have bd : 2^B ≤ 2^B*3967^i*w^j := (Nat.le_mul_of_pos_right _ rp).trans (Nat.le_mul_of_pos_right _ wp)
    have clash : (2:ℕ)^66 ≤ 2*65537^4 := powB.trans (bd.trans cap)
    norm_num at clash
  have threshold : 2*65537^4 < (3967:ℕ)^6 := by norm_num
  have ib : i<6 := by
    by_contra! bad
    have bd : 3967^i ≤ 2^B*3967^i*w^j := (Nat.le_mul_of_pos_left _ bp).trans (Nat.le_mul_of_pos_right _ wp)
    exact threshold.not_ge ((Nat.pow_le_pow_right (by decide : 0<3967) bad).trans (bd.trans cap))
  have jb : j<6 := by
    by_contra! bad
    have bd : w^j ≤ 2^B*3967^i*w^j := Nat.le_mul_of_pos_left _ (Nat.mul_pos bp rp)
    exact threshold.not_ge ((Nat.pow_le_pow_right (by decide : 0<3967) bad).trans
      ((Nat.pow_le_pow_left wl j).trans (bd.trans cap)))
  have a := List.all_eq_true.mp gain_table h hh
  have b := List.all_eq_true.mp a w hw
  have c := List.all_eq_true.mp b i (List.mem_range.mpr ib)
  have d := List.all_eq_true.mp c j (List.mem_range.mpr jb)
  have e := List.all_eq_true.mp d B (List.mem_range.mpr bsmall)
  cases ok : fitsGain (65537^h) (2^B*3967^i*w^j) G with
  | false => rfl
  | true =>
    have hit : compulsoryGroups.sublists.any (fitsGain (65537^h) (2^B*3967^i*w^j)) = true :=
      List.any_eq_true.mpr ⟨G,hg,ok⟩
    simp [gainTest,lower,upper,hit] at e

/-- Five is the first exterior exponent to pass these particular windows. -/
theorem gain_five_survives :
    fitsGain (65537^5) (2^69*3967) [[3,5,19,607,19423],[7,223]] = true := by decide +kernel

end Erdos1052SeedRowSplitting
