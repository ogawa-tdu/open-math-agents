import H2FermatSeedValuation

/-! Individual contributions along a simple-prime tree below a shifted power. -/

namespace Erdos1052SupplierConcentration
open Erdos1052H2Supply Erdos1052H2Supply.Support Erdos1052SeedFactors
open Erdos1052SeedRecursion Erdos1052SeedActual Erdos1052H2SeedForest

/-- A vertex below X+1 gives X+D = L*(p+1), with a small positive D.
The cofactor at the first vertex continues to divide L. -/
theorem visit_row {n X p : ℕ}
    (hp : p ∈ visits (kids n) (children n (X+1))) :
    ∃ P ∈ children n (X+1), ∃ C L D : ℕ,
      X+1 = P*C ∧ C ∣ L ∧ 0 < D ∧ D ≤ 2*L ∧ X+D = L*(p+1) := by
  have descend {C : ℕ} (fuel x L D : ℕ) (hx : x ∈ simple n)
      (div : C ∣ L) (pos : 0 < D) (cap : D ≤ 2*L) (eq : X+D = L*(x+1))
      (vis : p ∈ occurrences (kids n) fuel x) :
      ∃ M E : ℕ, C ∣ M ∧ 0 < E ∧ E ≤ 2*M ∧ X+E = M*(p+1) := by
    induction fuel generalizing x L D with
    | zero => simp [occurrences] at vis
    | succ f ih =>
      simp only [occurrences,List.mem_cons,List.mem_flatMap,Finset.mem_toList] at vis
      rcases vis with rfl | ⟨y,hy,more⟩
      · exact ⟨L,D,div,pos,cap,eq⟩
      · obtain ⟨c,hc⟩ := child_dvd hy
        have lt := child_lt hx hy
        have c2 : 2 ≤ c := by
          by_contra! small
          interval_cases c <;> simp_all <;> omega
        have le : 2*L ≤ L*c := by simpa [Nat.mul_comm] using Nat.mul_le_mul_left L c2
        refine ih y (L*c) (D+L*c) (child_simple hy) (dvd_mul_of_dvd_left div _) (by omega)
          (by omega) ?_ more
        calc
          X + (D+L*c) = (X+D)+L*c := by omega
          _ = L*(y*c)+L*c := by rw [eq,hc]
          _ = (L*c)*(y+1) := by ring
  simp only [visits,List.mem_flatMap,Finset.mem_toList] at hp
  obtain ⟨P,hP,visit⟩ := hp
  obtain ⟨C,hC⟩ := child_dvd hP
  have cpos : 0 < C := by by_contra! bad; simp [show C=0 by omega] at hC
  obtain ⟨L,D,div,pos,cap,eq⟩ := descend (P+1) P C (C+1) (child_simple hP)
    (dvd_refl C) (by omega) (by omega) (by nlinarith only [hC]) visit
  exact ⟨P,hP,C,L,D,hC,div,pos,cap,eq⟩

private theorem square_lt_of_row {X p L D u : ℕ}
    (divX : u ∣ X) (divP : u ∣ p+1) (u4 : u%4=1) (large : 1<u)
    (ep : 2 ∣ p+1) (el : 2 ∣ L) (pos : 0<D) (cap : D≤2*L)
    (row : X+D=L*(p+1)) : u^2<X := by
  have divD := (Nat.dvd_add_right divX).mp
    (show u ∣ X+D by rw [row]; exact dvd_mul_of_dvd_right divP L)
  have small := Nat.le_of_dvd pos divD
  obtain ⟨j,hj⟩ := el
  have gap : u+3 ≤ 2*L := by omega
  obtain ⟨c,hc⟩ := divP
  have c2 : 2 ≤ c := by
    by_contra! bad
    interval_cases c <;> simp_all <;> omega
  have lower := Nat.mul_le_mul_left L (Nat.mul_le_mul_left u c2)
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le (show 2≤u by omega)
  rw [hv] at lower gap hc ⊢
  have both := Nat.mul_le_mul_right (v+1) gap
  rw [hc] at row
  nlinarith only [lower,both,cap,row]

/-- A positive contribution by one vertex below its own shifted prime power
is strictly less than half the exponent for every z congruent to one mod four. -/
theorem inside_strict_half {n z p : ℕ} (perf : ByUnitaryProduct n) (zp : z.Prime)
    (z4 : z%4=1) (hp : p ∈ inside n z) (hit : 0 < (p+1).factorization z) :
    2*(p+1).factorization z < n.factorization z := by
  let k := (p+1).factorization z
  let g := n.factorization z
  have ps := simpleVisits_subset n z hp
  have budget := partial_budget (z:=z) perf (by omega) {p} (Finset.singleton_subset_iff.mpr ps)
  have kg : k ≤ g := by simpa [k,g] using budget
  have vis : p ∈ visits (kids n) (children n (z^g+1)) := List.mem_toFinset.mp hp
  obtain ⟨P,hP,C,L,D,hC,div,pos,cap,row⟩ := visit_row vis
  have zmod : z ≡ 1 [MOD 4] := z4
  have pow4 (e : ℕ) : z^e % 4 = 1 := by
    have h : z^e ≡ 1 [MOD 4] := by simpa only [one_pow] using zmod.pow e
    exact h
  have evenX : 2 ∣ z^g+1 := by have := pow4 g; omega
  have evenC : 2 ∣ C := by
    rw [hC] at evenX
    apply (Nat.prime_two.dvd_mul.mp evenX).resolve_left
    exact fun h => (mem_simple (child_simple hP)).2.1
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (Nat.prime_of_mem_primeFactors
        (mem_simple (child_simple hP)).1)).mp h).symm
  have uk : 1 < z^k := by
    have h := Nat.pow_le_pow_right zp.pos (show 1≤k from hit)
    rw [pow_one] at h
    exact lt_of_lt_of_le zp.one_lt h
  have sq := square_lt_of_row (pow_dvd_pow z kg)
    ((zp.pow_dvd_iff_le_factorization (by omega : p+1≠0)).mpr (le_refl k))
    (pow4 k) uk (simple_shift_even ps) (evenC.trans div) pos cap row
  change 2*k < g
  by_contra! bad
  have cmp := Nat.pow_le_pow_right zp.pos bad
  rw [Nat.mul_comm 2 k,pow_mul] at cmp
  exact sq.not_ge cmp

/-- Uniform over all classified Fermat layers t >= 2. -/
theorem candidate_layer_inside_strict_half {n t z p : ℕ}
    (cand : n ∈ Erdos1052H2Audit.candidates) (ht : 1<t) (zp : z.Prime)
    (zd : z ∣ Nat.fermatNumber t) (hp : p ∈ inside n z)
    (hit : 0 < (p+1).factorization z) :
    2*(p+1).factorization z < n.factorization z := by
  obtain ⟨j,hj⟩ := Nat.fermat_primeFactors_one_lt t z ht zp zd
  have four : 4 ∣ 2^(t+2) := by rw [pow_add]; exact dvd_mul_left _ _
  obtain ⟨v,hv⟩ := four
  have h : z=4*(j*v)+1 := by rw [hj,hv]; ring
  exact inside_strict_half (candidate_data cand).1 zp (by omega) hp hit

/-- If at most two simple primes supply the fixed seed, an external one
must account for at least half of its exponent in n. -/
theorem layer_four_two_suppliers {n m w : ℕ} (cand : n ∈ Erdos1052H2Audit.candidates)
    (ha : padicValNat 2 n = 2^4*m) (hm : Odd m)
    (hs : ∀ q, q ∈ ({3967,w,65537} : Finset ℕ) ↔ q.Prime ∧ q≠2 ∧ q^2 ∣ n)
    (hw : w ∈ ([20809,21031,22531,23011,24391] : List ℕ))
    (few : ((simple n).filter (fun p => 0 < (p+1).factorization 65537)).card ≤ 2) :
    ∃ p ∈ simple n, p ∉ inside n 65537 ∧ n.factorization 65537 ≤ 2*(p+1).factorization 65537 := by
  let v := fun p : ℕ => (p+1).factorization 65537
  let S := (simple n).filter (fun p => 0<v p)
  obtain ⟨zp,z2,sq⟩ := (hs 65537).mp (by simp)
  obtain ⟨_,_,par⟩ := (candidate_data cand).2.2.2 65537 zp z2 sq (by decide)
  obtain ⟨h,hh⟩ := par
  have bal := Erdos1052LayerCuts.layer_four_simple_balance cand ha hm hs hw
  have eq : (∑ p∈S,v p) = ∑ p∈simple n,v p := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro p hp out
    by_contra! nz
    exact out (Finset.mem_filter.mpr ⟨hp,by omega⟩)
  change (∑ p∈simple n,v p)+1 = n.factorization 65537 at bal
  rw [←eq] at bal
  have big : ∃ p∈S, h≤v p := by
    by_contra! small
    have bound := Finset.sum_le_sum (s:=S) (g:=fun _ => h-1)
      (f:=v) (fun p hp => show v p ≤ h-1 by have := small p hp; omega)
    simp only [Finset.sum_const,nsmul_eq_mul] at bound
    have count := Nat.mul_le_mul_right (h-1) (show S.card≤2 from few)
    have limit : (∑ p∈S,v p) ≤ 2*(h-1) := bound.trans count
    omega
  obtain ⟨p,hp,high⟩ := big
  obtain ⟨ps,hit⟩ := Finset.mem_filter.mp hp
  have high' : n.factorization 65537 ≤ 2*v p := by omega
  refine ⟨p,ps,?_,high'⟩
  intro internal
  exact (inside_strict_half (candidate_data cand).1 zp (by decide) internal hit).not_ge high'

/-- An effective test at any root. The positive representative of -X modulo u
is at most the correction D, including the case u divides X. -/
theorem residue_budget {X u p L D : ℕ} (up : 0<u) (hit : u ∣ p+1)
    (large : 2*u ≤ p+1) (pos : 0<D) (cap : D≤2*L) (row : X+D=L*(p+1)) :
    (u-X%u)*(u-1) ≤ X := by
  have zero : (X+D)%u=0 := Nat.mod_eq_zero_of_dvd
    (show u ∣ X+D by rw [row]; exact dvd_mul_of_dvd_right hit L)
  have rx := Nat.mod_lt X up
  have residue : u-X%u ≤ D := by
    by_contra! small
    rw [Nat.add_mod,Nat.mod_eq_of_lt (show D<u by omega),
      Nat.mod_eq_of_lt (show X%u+D<u by omega)] at zero
    omega
  have lower := Nat.mul_le_mul_left L large
  have both := Nat.mul_le_mul_right (u-1) (show u-X%u ≤ 2*L by omega)
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le (show 1≤u by omega)
  have sub : u-1=v := by omega
  rw [sub] at both ⊢
  rw [hv] at lower
  nlinarith only [both,lower,row,cap]

/-- The residue condition applied to an actual vertex below b^v_b(n)+1. -/
theorem tree_residue {n b p u : ℕ} (hp : p ∈ inside n b) (oddU : u%2=1)
    (hit : u ∣ p+1) :
    (u-(b^n.factorization b)%u)*(u-1) ≤ b^n.factorization b := by
  have ps := simpleVisits_subset n b hp
  have evenP := simple_shift_even ps
  obtain ⟨c,hc⟩ := hit
  have c2 : 2 ≤ c := by
    by_contra! bad
    interval_cases c <;> simp_all <;> omega
  have large : 2*u≤p+1 := by rw [hc,Nat.mul_comm 2]; exact Nat.mul_le_mul_left u c2
  have vis : p ∈ visits (kids n) (children n (b^(n.factorization b)+1)) := List.mem_toFinset.mp hp
  obtain ⟨P,hP,C,L,D,_,_,pos,cap,row⟩ := visit_row vis
  exact residue_budget (by omega) (show u∣p+1 from ⟨c,hc⟩) large pos cap row

private def rejected (b e j : ℕ) : Prop :=
  let u := 65537^j
  let X := b^e
  X < (u-X%u)*(u-1)

private instance (b e j : ℕ) : Decidable (rejected b e j) := by unfold rejected; infer_instance

private def otherBases : List ℕ := [20809,21031,22531,23011,24391]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
private theorem windows :
    ([32,64,127] : List ℕ).all (fun k =>
      (((List.range (2*k+1)).all (fun m => decide (m%2=1 → rejected 2 (16*m) k))) &&
      ((List.range (if k=32 then 43 else if k=64 then 86 else 170)).all (fun i => decide (rejected 3967 (2*i+1) k)))) &&
      (otherBases.all (fun w => (List.range (if k=32 then 5 else if k=64 then 9 else 18)).all
        (fun i => decide (rejected w (16*i) k))))) = true := by
  decide +kernel

private theorem passes {n b p k : ℕ} (hp : p ∈ inside n b) (hit : 65537^k ∣ p+1) :
    ¬rejected b (n.factorization b) k := by
  have mod2 : 65537 ≡ 1 [MOD 2] := by decide
  have oddU : 65537^k ≡ 1 [MOD 2] := by simpa only [one_pow] using mod2.pow k
  exact not_lt_of_ge (tree_residue hp oddU hit)

theorem binary_supplier_window {n m p k : ℕ} (ha : n.factorization 2=16*m)
    (hm : Odd m) (hp : p ∈ inside n 2) (hk : k ∈ ([32,64,127] : List ℕ))
    (hit : 65537^k ∣ p+1) : 2*k+1 ≤ m := by
  have table := List.all_eq_true.mp windows k hk
  simp only [Bool.and_eq_true] at table
  have ok := passes hp hit
  rw [ha] at ok
  by_contra! small
  have test := List.all_eq_true.mp table.1.1 m (List.mem_range.mpr small)
  exact ok (of_decide_eq_true test (Nat.odd_iff.mp hm))

theorem odd_supplier_window {n p k : ℕ} (he : Odd (n.factorization 3967))
    (hp : p ∈ inside n 3967) (hk : k ∈ ([32,64,127] : List ℕ)) (hit : 65537^k ∣ p+1) :
    2*(if k=32 then 43 else if k=64 then 86 else 170)+1 ≤ n.factorization 3967 := by
  have table := List.all_eq_true.mp windows k hk
  simp only [Bool.and_eq_true] at table
  have ok := passes hp hit
  obtain ⟨i,hi⟩ := he
  rw [hi] at ok ⊢
  by_contra! small
  exact ok (of_decide_eq_true (List.all_eq_true.mp table.1.2 i (List.mem_range.mpr (by omega))))

theorem other_supplier_window {n w p k : ℕ} (hw : w ∈ ([20809,21031,22531,23011,24391] : List ℕ))
    (hf : 16 ∣ n.factorization w) (hp : p ∈ inside n w) (hk : k ∈ ([32,64,127] : List ℕ))
    (hit : 65537^k ∣ p+1) : 16*(if k=32 then 5 else if k=64 then 9 else 18) ≤ n.factorization w := by
  have table := List.all_eq_true.mp windows k hk
  simp only [Bool.and_eq_true] at table
  have ok := passes hp hit
  obtain ⟨i,hi⟩ := hf
  rw [hi] at ok ⊢
  by_contra! small
  have entry := List.all_eq_true.mp table.2 w hw
  exact ok (of_decide_eq_true (List.all_eq_true.mp entry i (List.mem_range.mpr (by omega))))

end Erdos1052SupplierConcentration
