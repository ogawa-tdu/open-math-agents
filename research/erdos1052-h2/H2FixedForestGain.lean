import H2FermatSeedValuation
import SeedForestReceiver

/-! Fixed-seed forest cancellation and exact abundance windows for its exterior supply. -/
namespace Erdos1052FixedForestGain
open Erdos1052H2Supply Erdos1052H2Supply.Support Erdos1052H2Audit
open Erdos1052SeedFactors Erdos1052SeedRecursion Erdos1052SeedActual Erdos1052H2SeedForest

/-- A simple prime is in the seed forest exactly when its unique owner is
the seed or another vertex of the forest. -/
theorem inside_iff_owner {n z p b : ℕ} (perf : ByUnitaryProduct n)
    (zm : z∈n.primeFactors) (ps : p∈simple n) (bm : b∈n.primeFactors)
    (edge : p∣1+b^n.factorization b) :
    p∈inside n z ↔ b=z ∨ b∈inside n z := by
  have child {N : ℕ} (hd : p∣N) (pos : N≠0) : p∈children n N :=
    Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors (mem_simple ps).1,hd,pos⟩,ps⟩
  constructor
  · intro mem
    change p∈(visits (kids n) (children n (z^n.factorization z+1))).toFinset at mem
    simp only [visits,List.mem_toFinset,List.mem_flatMap,Finset.mem_toList] at mem
    obtain ⟨r,hr,path⟩ := mem
    have owner (x fuel : ℕ) (xs : x∈simple n) (xi : x∈inside n z)
        (hx : p∈occurrences (kids n) fuel x) : p=x ∨ b∈inside n z := by
      induction fuel generalizing x with
      | zero => simp [occurrences] at hx
      | succ f ih =>
        simp only [occurrences,List.mem_cons,List.mem_flatMap,Finset.mem_toList] at hx
        rcases hx with eq | ⟨y,hy,more⟩
        · exact Or.inl eq
        · right
          rcases ih y (child_simple hy) (visit_child xi hy) more with eq | h
          · have hit : p∣1+x^n.factorization x := by
              simpa only [eq,(mem_simple xs).2.2,pow_one,Nat.add_comm 1] using child_dvd hy
            rwa [unique_owner perf ps bm (mem_simple xs).1 edge hit]
          · exact h
    have ri : r∈inside n z := roots_subset_visits n _ hr
    rcases owner r (r+1) (child_simple hr) ri path with eq | h
    · have hit : p∣1+z^n.factorization z := by
        simpa only [eq,Nat.add_comm 1] using child_dvd hr
      exact Or.inl (unique_owner perf ps bm zm edge hit)
    · exact Or.inr h
  · rintro (rfl | bi)
    · exact roots_subset_visits n _ (child (by simpa only [Nat.add_comm 1] using edge) (by omega))
    · have bs := simpleVisits_subset n z bi
      have hit : p∣b+1 := by simpa only [(mem_simple bs).2.2,pow_one,Nat.add_comm 1] using edge
      exact visit_child bi (child hit (by omega))

/-- Cancelling every simple numerator prime against its unique denominator
in the actual seed forest leaves exactly the three other terminal bases. -/
theorem fixed_forest_cancellation {n w : ℕ} (c : n∈candidates)
    (hs : ∀ q, q∈({3967,w,65537} : Finset ℕ) ↔ q.Prime ∧ q≠2 ∧ q^2∣n)
    (hw : w∈([20809,21031,22531,23011,24391] : List ℕ)) :
    ∃ B i j : ℕ,
      (∏ b∈insert 65537 (inside n 65537), (1+b^n.factorization b)) =
      2^B * 3967^i * w^j * 65537^(∑ p∈inside n 65537,k 65537 p) * ∏ p∈inside n 65537,p := by
  classical
  let z : ℕ := 65537
  let T := inside n z
  let S := insert z T
  let A : Finset ℕ := {2,3967,w,z}
  let F := fun b : ℕ => 1+b^n.factorization b
  let N := ∏ b∈S,F b
  have perf := (candidate_data c).1
  obtain ⟨zp,z2,zsq⟩ := (hs z).mp (by simp [z])
  have zg := (zp.pow_dvd_iff_le_factorization perf.2.ne').mp zsq
  have zm := Nat.mem_primeFactors.mpr ⟨zp,(dvd_pow_self z (by decide : 2≠0)).trans zsq,perf.2.ne'⟩
  have zt : z∉T := by
    intro h
    have := (mem_simple (simpleVisits_subset n z h)).2.2
    omega
  have incl : S⊆n.primeFactors :=
    Finset.insert_subset zm (fun p hp => (mem_simple (simpleVisits_subset n z hp)).1)
  have dvdAll : N∣2*n := by
    rw [←perf.1]
    exact Finset.prod_dvd_prod_of_subset _ _ _ incl
  have nz : N≠0 := Finset.prod_ne_zero_iff.mpr (fun p _ => by dsimp [F]; omega)
  have iffS {p : ℕ} (ps : p∈simple n) : p∣N ↔ p∈T := by
    have pp := Nat.prime_of_mem_primeFactors (mem_simple ps).1
    have all : p∣∏ b∈n.primeFactors,F b := by
      change p∣∏ b∈n.primeFactors,(1+b^n.factorization b)
      rw [perf.1]
      exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors (mem_simple ps).1) 2
    obtain ⟨b,bm,edge⟩ := (pp.prime.dvd_finsetProd_iff _).mp all
    constructor
    · intro pn
      obtain ⟨y,ym,hit⟩ := (pp.prime.dvd_finsetProd_iff _).mp pn
      exact (inside_iff_owner perf zm ps (incl ym) hit).mpr (Finset.mem_insert.mp ym)
    · intro pt
      have bs : b∈S := Finset.mem_insert.mpr ((inside_iff_owner perf zm ps bm edge).mp pt)
      exact edge.trans (Finset.dvd_prod_of_mem F bs)
  have inclN : N.primeFactors ⊆ A∪T := by
    intro p pm
    by_cases pa : p∈A
    · exact Finset.mem_union_left _ pa
    · have pp := Nat.prime_of_mem_primeFactors pm
      have nd := Nat.dvd_of_mem_primeFactors pm
      have p2 : p≠2 := by intro eq; exact pa (by simp [A,eq])
      have pn := (pp.dvd_mul.mp (nd.trans dvdAll)).resolve_left
        (fun d => p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp d))
      have outside : p∉({3967,w,65537} : Finset ℕ) := fun h => pa (Finset.mem_insert.mpr (Or.inr h))
      have ps := simple_of_dvd perf.2.ne' hs pp p2 pn outside
      exact Finset.mem_union_right _ ((iffS ps).mp nd)
  have dis : Disjoint A T := Finset.disjoint_left.mpr (by
    intro p pa pt
    have info := mem_simple (simpleVisits_subset n z pt)
    rcases Finset.mem_insert.mp pa with rfl | pr
    · exact info.2.1 rfl
    · obtain ⟨pp,_,sq⟩ := (hs p).mp pr
      have := (pp.pow_dvd_iff_le_factorization perf.2.ne').mp sq
      omega)
  have ones (p : ℕ) (pt : p∈T) : N.factorization p=1 := by
    have ps := simpleVisits_subset n z pt
    have info := mem_simple ps
    have pos := (Nat.prime_of_mem_primeFactors info.1).factorization_pos_of_dvd nz ((iffS ps).mpr pt)
    have le := (Nat.factorization_le_iff_dvd nz (Nat.mul_ne_zero (by decide : (2:ℕ)≠0) perf.2.ne')).mpr dvdAll p
    rw [Nat.factorization_mul (by decide) perf.2.ne',Finsupp.add_apply,Nat.prime_two.factorization,
      Finsupp.single_eq_of_ne info.2.1,info.2.2] at le
    omega
  have seed : N.factorization z=∑ p∈T,k z p := by
    dsimp only [N,S]
    rw [Nat.factorization_prod (fun p _ => by dsimp [F]; omega),Finsupp.finsetSum_apply,
      Finset.sum_insert zt]
    have no : ¬z∣F z := by
      intro d
      have a : z∣z^n.factorization z := dvd_pow_self z (by omega)
      have one := (Nat.dvd_add_left a).mp d
      exact zp.not_dvd_one one
    rw [Nat.factorization_eq_zero_of_not_dvd no,zero_add]
    apply Finset.sum_congr rfl
    intro p hp
    simp only [F,k,(mem_simple (simpleVisits_subset n z hp)).2.2,pow_one,Nat.add_comm 1]
  let f := fun p => p^N.factorization p
  have full : N=∏ p∈A∪T,f p := by
    calc
      N = ∏ p∈N.primeFactors,f p := Nat.prod_primeFactors_pow_factorization nz
      _ = ∏ p∈A∪T,f p := Finset.prod_subset inclN (by
        intro p _ miss
        have no : N.factorization p=0 := Finsupp.notMem_support_iff.mp miss
        simp [f,no])
  have wp : 3967<w ∧ w<65537 := by simp only [List.mem_cons,List.not_mem_nil,or_false] at hw; omega
  have az : (∏ p∈A,f p)=f 2*f 3967*f w*f z := by
    have n2 : 2≠w := by omega
    have nr : 3967≠w := by omega
    have nw : w≠z := by dsimp [z]; omega
    simp [A,z,Finset.prod_insert,n2,nr,nw,mul_assoc]
  have tp : (∏ p∈T,f p)=∏ p∈T,p := Finset.prod_congr rfl (fun p hp => by simp [f,ones p hp])
  rw [Finset.prod_union dis,az,tp] at full
  refine ⟨N.factorization 2,N.factorization 3967,N.factorization w,?_⟩
  simpa only [f,seed] using full

/-! Exact abundance windows for the five-base fixed branch. -/

def compulsoryGroups : List (List ℕ) :=
  [[3,5,19,607,19423], [7,223], [8191,16381], [7933,63463]]


/-- Under the fixed-branch simple support, each compulsory ownership chain
belongs to the forest all at once. The repeated owner keeps 31 outside. -/
theorem compulsory_groups_inside {n : ℕ} (c : n∈candidates)
    (sq : 65537^2∣n) (Rsq : 3967^2∣n) (oddR : Odd (n.factorization 3967))
    (sm : ∀ p∈31::compulsoryGroups.flatten, p∈simple n) :
    31∉inside n 65537 ∧
      ∀ G∈compulsoryGroups, ∀ p∈G, (p∈inside n 65537 ↔ G.headD 0∈inside n 65537) := by
  have perf := (candidate_data c).1
  have zp : Nat.Prime 65537 := by norm_num
  have zm := Nat.mem_primeFactors.mpr ⟨zp,(dvd_pow_self 65537 (by decide : 2≠0)).trans sq,perf.2.ne'⟩
  have pair (p q : ℕ) (pm : p∈31::compulsoryGroups.flatten)
      (qm : q∈31::compulsoryGroups.flatten) (ne : q≠65537) (dv : p∣q+1) :
      p∈inside n 65537 ↔ q∈inside n 65537 := by
    have qs := mem_simple (sm q qm)
    have dd : p∣1+q^n.factorization q := by simpa only [qs.2.2,pow_one,Nat.add_comm 1] using dv
    simpa only [ne,false_or] using inside_iff_owner perf zm (sm p pm) qs.1 dd
  have a := pair 3 5 (by decide) (by decide) (by decide) (by decide)
  have b := pair 5 19 (by decide) (by decide) (by decide) (by decide)
  have d := pair 19 607 (by decide) (by decide) (by decide) (by decide)
  have e := pair 607 19423 (by decide) (by decide) (by decide) (by decide)
  have f := pair 7 223 (by decide) (by decide) (by decide) (by decide)
  have g := pair 8191 16381 (by decide) (by decide) (by decide) (by decide)
  have h := pair 7933 63463 (by decide) (by decide) (by decide) (by decide)
  constructor
  · have Rpos : 0<n.factorization 3967 := by obtain ⟨v,hv⟩ := oddR; omega
    have Rmem : 3967∈n.primeFactors := Finsupp.mem_support_iff.mpr Rpos.ne'
    have shift : 3967+1 ∣ 3967^n.factorization 3967+1 := by
      simpa using oddR.nat_add_dvd_pow_add_pow 3967 1
    have edge : 31∣1+3967^n.factorization 3967 := by
      rw [Nat.add_comm 1]
      exact (by decide : 31∣3967+1).trans shift
    intro p31
    rcases (inside_iff_owner perf zm (sm 31 (by decide)) Rmem edge).mp p31 with bad | rIn
    · norm_num at bad
    · have Rone := (mem_simple (simpleVisits_subset n 65537 rIn)).2.2
      have rp : Nat.Prime 3967 := by norm_num
      have Rtwo := (rp.pow_dvd_iff_le_factorization perf.2.ne').mp Rsq
      omega
  · intro G mem p hp
    simp only [compulsoryGroups,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl
    all_goals simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    all_goals simp only [List.headD_cons]
    · rcases hp with rfl | rfl | rfl | rfl | rfl
      · rfl
      · exact a.symm
      · exact (a.trans b).symm
      · exact ((a.trans b).trans d).symm
      · exact (((a.trans b).trans d).trans e).symm
    · rcases hp with rfl | rfl
      · rfl
      · exact f.symm
    · rcases hp with rfl | rfl
      · rfl
      · exact g.symm
    · rcases hp with rfl | rfl
      · rfl
      · exact h.symm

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
  if Z ≤ T ∧ T ≤ 2*Z then compulsoryGroups.sublists.all (fun G =>
    decide (fitsGain Z T G=true → h=5 ∧ B=69 ∧ i=1 ∧ j=0 ∧ G=[[3,5,19,607,19423],[7,223]]))
  else true

set_option maxRecDepth 32000 in
set_option maxHeartbeats 24000000 in
private theorem gain_table :
    ([2,3,4,5] : List ℕ).all (fun h => gainBases.all (fun w =>
    (List.range 7).all (fun i => (List.range 7).all (fun j =>
    (List.range 82).all (fun B => gainTest h w i j B))))) = true := by decide +kernel

/-- Complete projection through exterior supply five, with unrestricted
natural smooth exponents. -/
theorem fixed_small_exterior_unique {h w i j B : ℕ} {G : List (List ℕ)}
    (hh : h ∈ ([2,3,4,5] : List ℕ)) (hw : w ∈ ([20809,21031,22531,23011,24391] : List ℕ))
    (hg : G∈compulsoryGroups.sublists)
    (lower : 65537^h ≤ 2^B*3967^i*w^j)
    (upper : 2^B*3967^i*w^j ≤ 2*65537^h)
    (fit : fitsGain (65537^h) (2^B*3967^i*w^j) G = true) :
    h=5 ∧ B=69 ∧ i=1 ∧ j=0 ∧ G=[[3,5,19,607,19423],[7,223]] := by
  have h5 : h≤5 := by simp only [List.mem_cons,List.not_mem_nil,or_false] at hh; omega
  have wl : 3967≤w := by simp only [List.mem_cons,List.not_mem_nil,or_false] at hw; omega
  have lim := Nat.pow_le_pow_right (by decide : 0<65537) h5
  have cap : 2^B*3967^i*w^j ≤ 2*65537^5 := upper.trans (Nat.mul_le_mul_left 2 lim)
  have wp : 0<w^j := pow_pos (by omega) _
  have rp : 0<(3967:ℕ)^i := by positivity
  have bp : 0<(2:ℕ)^B := by positivity
  have bsmall : B<82 := by
    by_contra! bad
    have powB := Nat.pow_le_pow_right (by decide : 0<2) bad
    have bd : 2^B ≤ 2^B*3967^i*w^j := (Nat.le_mul_of_pos_right _ rp).trans (Nat.le_mul_of_pos_right _ wp)
    have clash : (2:ℕ)^82 ≤ 2*65537^5 := powB.trans (bd.trans cap)
    norm_num at clash
  have threshold : 2*65537^5 < (3967:ℕ)^7 := by norm_num
  have ib : i<7 := by
    by_contra! bad
    have bd : 3967^i ≤ 2^B*3967^i*w^j := (Nat.le_mul_of_pos_left _ bp).trans (Nat.le_mul_of_pos_right _ wp)
    exact threshold.not_ge ((Nat.pow_le_pow_right (by decide : 0<3967) bad).trans (bd.trans cap))
  have jb : j<7 := by
    by_contra! bad
    have bd : w^j ≤ 2^B*3967^i*w^j := Nat.le_mul_of_pos_left _ (Nat.mul_pos bp rp)
    exact threshold.not_ge ((Nat.pow_le_pow_right (by decide : 0<3967) bad).trans
      ((Nat.pow_le_pow_left wl j).trans (bd.trans cap)))
  have a := List.all_eq_true.mp gain_table h hh
  have b := List.all_eq_true.mp a w hw
  have c := List.all_eq_true.mp b i (List.mem_range.mpr ib)
  have d := List.all_eq_true.mp c j (List.mem_range.mpr jb)
  have e := List.all_eq_true.mp d B (List.mem_range.mpr bsmall)
  simp only [gainTest,if_pos (And.intro lower upper)] at e
  exact of_decide_eq_true (List.all_eq_true.mp e G hg) fit

theorem fixed_exterior_gain_gap {h w i j B : ℕ} {G : List (List ℕ)}
    (hh : h ∈ ([2,3,4] : List ℕ)) (hw : w ∈ ([20809,21031,22531,23011,24391] : List ℕ))
    (hg : G∈compulsoryGroups.sublists)
    (lower : 65537^h ≤ 2^B*3967^i*w^j)
    (upper : 2^B*3967^i*w^j ≤ 2*65537^h) :
    fitsGain (65537^h) (2^B*3967^i*w^j) G = false := by
  have h5 : h∈([2,3,4,5] : List ℕ) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hh ⊢
    rcases hh with eq | eq | eq
    · exact Or.inl eq
    · exact Or.inr (Or.inl eq)
    · exact Or.inr (Or.inr (Or.inl eq))
  cases ok : fitsGain (65537^h) (2^B*3967^i*w^j) G with
  | false => rfl
  | true =>
    have eq := (fixed_small_exterior_unique h5 hw hg lower upper ok).1
    simp [eq] at hh

/-- In the only surviving H=5 ledger, even one extra exterior simple prime
at most 292897 would make the combined abundance exceed two. -/
theorem gain_five_exterior_cut :
    2*65537^5*([31,8191,16381,7933,63463] : List ℕ).prod*292897 <
      2^69*3967*shiftedProduct [31,8191,16381,7933,63463]*(292897+1) := by decide +kernel

/-- Five is the first exterior exponent to pass these particular windows. -/
theorem gain_five_survives :
    fitsGain (65537^5) (2^69*3967) [[3,5,19,607,19423],[7,223]] = true := by decide +kernel


private def weight (n p : ℕ) : ℚ≥0 :=
  (↑(1+p^n.factorization p) : ℚ≥0) / ↑(p^n.factorization p)

private def gain (n : ℕ) (S : Finset ℕ) : ℚ≥0 := ∏ p∈S,weight n p

private theorem gain_ratio (n : ℕ) (S : Finset ℕ) :
    gain n S = (↑(∏ p∈S, (1+p^n.factorization p)) : ℚ≥0) / ↑(∏ p∈S,p^n.factorization p) := by
  simp only [gain,weight,Finset.prod_div_distrib,Nat.cast_prod]

private theorem gain_monotone {n : ℕ} {S V : Finset ℕ} (sub : S⊆V) (all : V⊆n.primeFactors) :
    gain n S ≤ gain n V := by
  apply Finset.prod_le_prod_of_subset_of_one_le' sub
  intro p hp _
  have pp := Nat.prime_of_mem_primeFactors (all hp)
  have pos : 0<(p^n.factorization p : ℕ) := pow_pos pp.pos _
  apply (le_div_iff₀ (by exact_mod_cast pos : (0:ℚ≥0)<↑(p^n.factorization p))).mpr
  rw [one_mul]
  exact_mod_cast (show p^n.factorization p≤1+p^n.factorization p by omega)

private theorem list_gain {n : ℕ} (L : List ℕ) (nodup : L.Nodup) (sm : ∀ p∈L,p∈simple n) :
    gain n L.toFinset = (↑(shiftedProduct L) : ℚ≥0) / ↑L.prod := by
  induction L with
  | nil => simp [gain,shiftedProduct]
  | cons p L ih =>
    obtain ⟨no,nd⟩ := List.nodup_cons.mp nodup
    have notin : p∉L.toFinset := by simpa using no
    have ps := (mem_simple (sm p (by simp))).2.2
    rw [List.toFinset_cons,show gain n (insert p L.toFinset) = weight n p * gain n L.toFinset by
      exact Finset.prod_insert notin]
    rw [ih nd (fun q h => sm q (List.mem_cons_of_mem p h))]
    simp only [shiftedProduct,List.map_cons,List.prod_cons,Nat.cast_mul,weight,ps,pow_one,
      Nat.add_comm 1 p,mul_div_mul_comm]

private theorem total_gain {n : ℕ} (perf : ByUnitaryProduct n) : gain n n.primeFactors=2 := by
  rw [gain_ratio,perf.1,←Nat.prod_primeFactors_pow_factorization perf.2.ne']
  have pos : (0:ℚ≥0)<↑n := by exact_mod_cast perf.2
  push_cast
  field_simp

/-- The exterior exponent is the seed valuation not supplied by the complete simple forest. -/
noncomputable def exterior (n : ℕ) : ℕ :=
  n.factorization 65537-∑ p∈inside n 65537,k 65537 p

private structure Ledger (n w : ℕ) where
  B : ℕ
  i : ℕ
  j : ℕ
  groups : List (List ℕ)
  allowed : groups∈compulsoryGroups.sublists
  membership : ∀ p, p∈groups.flatten ↔ p∈31::compulsoryGroups.flatten ∧ p∈inside n 65537
  ratio : gain n (insert 65537 (inside n 65537)) =
    (↑(2^B*3967^i*w^j : ℕ) : ℚ≥0)/↑(65537^exterior n : ℕ)
  lower : 65537^exterior n≤2^B*3967^i*w^j
  upper : 2^B*3967^i*w^j≤2*65537^exterior n
  fits : fitsGain (65537^exterior n) (2^B*3967^i*w^j) groups=true

private theorem actual_ledger {n w : ℕ} (c : n∈candidates)
    (hs : ∀ q, q∈({3967,w,65537} : Finset ℕ) ↔ q.Prime ∧ q≠2 ∧ q^2∣n)
    (hw : w∈([20809,21031,22531,23011,24391] : List ℕ))
    (oddR : Odd (n.factorization 3967)) (sm : ∀ p∈31::compulsoryGroups.flatten, p∈simple n) :
    Nonempty (Ledger n w) := by
  classical
  let z : ℕ := 65537
  let T := inside n z
  let K := ∑ p∈T,k z p
  let S := insert z T
  let F := 31::compulsoryGroups.flatten
  let H := n.factorization z-K
  have perf := (candidate_data c).1
  obtain ⟨zp,z2,sq⟩ := (hs z).mp (by simp [z])
  have Rsq := ((hs 3967).mp (by simp)).2.2
  have zm := Nat.mem_primeFactors.mpr ⟨zp,(dvd_pow_self z (by decide : 2≠0)).trans sq,perf.2.ne'⟩
  have outside := candidate_outside_two c zp z2 sq (by decide : z%3=2)
  change K+2≤n.factorization z at outside
  have gh : n.factorization z = K+H := by dsimp [H]; omega
  have binary : ∀ p∈T,n.factorization p=1 := fun p hp => (mem_simple (simpleVisits_subset n z hp)).2.2
  have zt : z∉T := by
    intro mem
    have := binary z mem
    have := (zp.pow_dvd_iff_le_factorization perf.2.ne').mp sq
    omega
  have si : S⊆n.primeFactors := Finset.insert_subset zm (fun p h => (mem_simple (simpleVisits_subset n z h)).1)
  have fi : F.toFinset⊆n.primeFactors := fun p h => (mem_simple (sm p (List.mem_toFinset.mp h))).1
  obtain ⟨no31,groups⟩ := compulsory_groups_inside c sq Rsq oddR sm
  let G := compulsoryGroups.filter (fun L => decide (L.headD 0∈T))
  have subG : G.Sublist compulsoryGroups := List.filter_sublist
  have gs := List.mem_sublists.mpr subG
  have memG (p : ℕ) : p∈G.flatten ↔ p∈F ∧ p∈T := by
    constructor
    · intro h
      obtain ⟨L,hL,hp⟩ := List.mem_flatten.mp h
      obtain ⟨mem,inside⟩ := List.mem_filter.mp hL
      exact ⟨List.mem_cons_of_mem _ (List.mem_flatten.mpr ⟨L,mem,hp⟩),
        (groups L mem p hp).mpr (of_decide_eq_true inside)⟩
    · rintro ⟨pf,pt⟩
      rcases List.mem_cons.mp pf with rfl | hit
      · exact (no31 pt).elim
      · obtain ⟨L,mem,hp⟩ := List.mem_flatten.mp hit
        exact List.mem_flatten.mpr ⟨L,List.mem_filter.mpr
          ⟨mem,decide_eq_true ((groups L mem p hp).mp pt)⟩,hp⟩
  have meet : S∩F.toFinset=G.flatten.toFinset := by
    ext p
    simp only [Finset.mem_inter,Finset.mem_insert,List.mem_toFinset,memG,S]
    have nf : z∉F := by decide
    constructor
    · rintro ⟨eq | pt,pf⟩
      · exact (nf (eq ▸ pf)).elim
      · exact ⟨pf,pt⟩
    · rintro ⟨pf,pt⟩
      exact ⟨Or.inr pt,pf⟩
  obtain ⟨B,i,j,rows⟩ := fixed_forest_cancellation c hs hw
  let M : ℕ := 2^B*3967^i*w^j
  change (∏ p∈S,(1+p^n.factorization p))=M*z^K*(∏ p∈T,p) at rows
  have den : (∏ p∈S,p^n.factorization p)=z^(K+H)*(∏ p∈T,p) := by
    rw [show S=insert z T by rfl,Finset.prod_insert zt,gh]
    exact congrArg _ (Finset.prod_congr rfl (fun p hp => by rw [binary p hp,pow_one]))
  have nzT : 0<(∏ p∈T,p) := Finset.prod_pos (fun p h => (Nat.prime_of_mem_primeFactors (mem_simple (simpleVisits_subset n z h)).1).pos)
  have ratio : gain n S=(↑M : ℚ≥0)/↑(z^H) := by
    rw [gain_ratio,rows,den,pow_add]
    simp only [Nat.cast_mul,Nat.cast_pow]
    have zpos : (0:ℚ≥0)<↑z := by norm_num [z]
    have tpos : (0:ℚ≥0)<↑(∏ p∈T,p) := by exact_mod_cast nzT
    field_simp <;> ring
  have whole := total_gain perf
  have ns : G.flatten.Nodup := by
    have test : compulsoryGroups.sublists.all (fun L => decide L.flatten.Nodup)=true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp test G gs)
  have li := list_gain G.flatten ns (fun p h => sm p ((memG p).mp h).1)
  have lf := list_gain F (by decide) sm
  have il : gain n G.flatten.toFinset ≤ gain n S :=
    gain_monotone (meet ▸ Finset.inter_subset_left) si
  have un : S∪F.toFinset⊆n.primeFactors := Finset.union_subset si fi
  have cap := (gain_monotone un (Finset.Subset.refl _)).trans_eq whole
  have joint : gain n (S∪F.toFinset)*gain n (S∩F.toFinset) = gain n S*gain n F.toFinset :=
    Finset.prod_union_inter
  have upper : gain n S*gain n F.toFinset ≤ 2*gain n G.flatten.toFinset := by
    rw [←joint,meet]
    exact mul_le_mul_of_nonneg_right cap zero_le
  have fp : 0<F.prod := by decide
  have ip : 0<G.flatten.prod := by
    have test : compulsoryGroups.sublists.all (fun L => decide (0<L.flatten.prod))=true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp test G gs)
  have zpH : 0<z^H := pow_pos zp.pos _
  have iz : (0:ℚ≥0)<↑G.flatten.prod := by exact_mod_cast ip
  have fz : (0:ℚ≥0)<↑F.prod := by exact_mod_cast fp
  have zz : (0:ℚ≥0)<↑(z^H) := by exact_mod_cast zpH
  rw [li,ratio] at il
  have lowerNat : shiftedProduct G.flatten*z^H≤M*G.flatten.prod := by
    exact_mod_cast (div_le_div_iff₀ iz zz).mp il
  rw [li,lf,ratio,div_mul_div_comm] at upper
  rw [←mul_div_assoc] at upper
  have natUpper : M*G.flatten.prod*shiftedProduct F≤2*z^H*shiftedProduct G.flatten*F.prod := by
    have v := (div_le_div_iff₀ (mul_pos zz fz) iz).mp upper
    exact_mod_cast (by simpa only [mul_assoc,mul_comm,mul_left_comm] using v :
      (↑M : ℚ≥0)*↑G.flatten.prod*↑(shiftedProduct F)≤2*↑(z^H)*↑(shiftedProduct G.flatten)*↑F.prod)
  have lowG := gain_monotone (S:=∅) (Finset.empty_subset S) si
  have highG := (gain_monotone si (Finset.Subset.refl _)).trans_eq whole
  rw [ratio] at lowG highG
  have low : z^H≤M := by
    simp only [gain,Finset.prod_empty] at lowG
    exact_mod_cast (by simpa only [one_mul] using (le_div_iff₀ zz).mp lowG : (↑(z^H):ℚ≥0)≤↑M)
  have high : M≤2*z^H := by exact_mod_cast (div_le_iff₀ zz).mp highG
  have fit : fitsGain (z^H) M G=true := decide_eq_true ⟨lowerNat,natUpper⟩
  exact ⟨⟨B,i,j,G,gs,memG,ratio,low,high,fit⟩⟩

/-- The classified fixed seed requires five exterior units. -/
theorem fixed_exterior_five {n w : ℕ} (c : n∈candidates)
    (hs : ∀ q, q∈({3967,w,65537} : Finset ℕ) ↔ q.Prime ∧ q≠2 ∧ q^2∣n)
    (hw : w∈([20809,21031,22531,23011,24391] : List ℕ))
    (oddR : Odd (n.factorization 3967)) (sm : ∀ p∈31::compulsoryGroups.flatten, p∈simple n) :
    (∑ p∈inside n 65537,k 65537 p)+5 ≤ n.factorization 65537 := by
  obtain ⟨L⟩ := actual_ledger c hs hw oddR sm
  obtain ⟨zp,z2,sq⟩ := (hs 65537).mp (by simp)
  have outside := candidate_outside_two c zp z2 sq (by decide)
  by_contra! small
  have h : exterior n∈([2,3,4] : List ℕ) := by simp [exterior]; omega
  exact Bool.noConfusion (L.fits.symm.trans (fixed_exterior_gain_gap h hw L.allowed L.lower L.upper))

private theorem five_cut_arithmetic {p : ℕ}
    (h : (2^69*3967)*((p+1)*shiftedProduct [31,8191,16381,7933,63463])
      ≤ 2*(65537^5*(p*([31,8191,16381,7933,63463] : List ℕ).prod))) : 292897<p := by
  norm_num [shiftedProduct] at h
  omega

private theorem clear_gain_bound {a b c d : ℕ}
    (pos : 0<b*d) (h : (↑a : ℚ≥0)*↑c/(↑b*↑d) ≤ 2) : a*c≤2*(b*d) := by
  have hz : (0:ℚ≥0)<↑b*↑d := by exact_mod_cast pos
  exact_mod_cast (div_le_iff₀ hz).mp h

set_option maxRecDepth 16000 in
/-- At exterior supply five every extra exterior simple prime exceeds 292897. -/
theorem five_exterior_prime_cut {n w p : ℕ} (c : n∈candidates)
    (hs : ∀ q, q∈({3967,w,65537} : Finset ℕ) ↔ q.Prime ∧ q≠2 ∧ q^2∣n)
    (hw : w∈([20809,21031,22531,23011,24391] : List ℕ))
    (oddR : Odd (n.factorization 3967)) (sm : ∀ q∈31::compulsoryGroups.flatten, q∈simple n)
    (five : exterior n=5) (ps : p∈simple n) (out : p∉inside n 65537)
    (other : p∉([31,8191,16381,7933,63463] : List ℕ)) : 292897<p := by
  classical
  let O := [31,8191,16381,7933,63463]
  let S := insert 65537 (inside n 65537)
  obtain ⟨L⟩ := actual_ledger c hs hw oddR sm
  obtain ⟨_,B,i,j,groups⟩ := fixed_small_exterior_unique
    (show exterior n∈([2,3,4,5] : List ℕ) by simp [five]) hw L.allowed L.lower L.upper L.fits
  have ratio := L.ratio
  rw [five,B,i,j] at ratio
  simp only [pow_one,pow_zero,mul_one] at ratio
  have smallO : ∀ q∈O, q∈31::compulsoryGroups.flatten ∧
      q∉([[3,5,19,607,19423],[7,223]] : List (List ℕ)).flatten ∧ q≠65537 := by
    intro q hq
    simp only [O,List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> decide
  have dis : Disjoint S (p::O).toFinset := Finset.disjoint_left.mpr (by
    intro q qi ql
    rcases List.mem_cons.mp (List.mem_toFinset.mp ql) with rfl | qo
    · rcases Finset.mem_insert.mp qi with pe | pi
      · have rep := ((hs 65537).mp (by simp)).2.2
        have pp := ((hs 65537).mp (by simp)).1
        have v := (pp.pow_dvd_iff_le_factorization (candidate_data c).1.2.ne').mp rep
        have one := (mem_simple ps).2.2
        rw [pe] at one
        omega
      · exact out pi
    · obtain ⟨pf,notin,ne⟩ := smallO q qo
      rcases Finset.mem_insert.mp qi with eq | pt
      · exact ne eq
      · have mem := (L.membership q).mpr ⟨pf,pt⟩
        rw [groups] at mem
        exact notin mem)
  have simpleO : ∀ q∈p::O, q∈simple n := by
    intro q h
    rcases List.mem_cons.mp h with rfl | qo
    · exact ps
    · exact sm q (smallO q qo).1
  have si : S⊆n.primeFactors := by
    apply Finset.insert_subset
    · obtain ⟨pp,_,sq⟩ := (hs 65537).mp (by simp)
      exact Nat.mem_primeFactors.mpr ⟨pp,(dvd_pow_self 65537 (by decide : 2≠0)).trans sq,
        (candidate_data c).1.2.ne'⟩
    · exact fun q h => (mem_simple (simpleVisits_subset n 65537 h)).1
  have subset : S∪(p::O).toFinset⊆n.primeFactors := Finset.union_subset si
    (fun q h => (mem_simple (simpleO q (List.mem_toFinset.mp h))).1)
  have bound := (gain_monotone subset (Finset.Subset.refl _)).trans_eq (total_gain (candidate_data c).1)
  change (∏ q∈S∪(p::O).toFinset,weight n q)≤2 at bound
  rw [Finset.prod_union dis] at bound
  change gain n S*gain n (p::O).toFinset≤2 at bound
  rw [ratio,list_gain (p::O) (List.nodup_cons.mpr ⟨other,by decide⟩) simpleO,div_mul_div_comm] at bound
  have ppos := (Nat.prime_of_mem_primeFactors (mem_simple ps).1).pos
  have op : 0<O.prod := by decide
  have pos : 0<(65537^5)*(p::O).prod :=
    Nat.mul_pos (by decide : 0<(65537:ℕ)^5) (Nat.mul_pos ppos op)
  exact five_cut_arithmetic (clear_gain_bound pos bound)

private theorem fixed_simple_data {n : ℕ} (c : n∈candidates)
    (extra : ({7933,8191,16381,19423,63463} : Finset ℕ) ⊆ simple n) :
    Odd (n.factorization 3967) ∧ ∀ p∈31::compulsoryGroups.flatten, p∈simple n := by
  have oddR : Odd (n.factorization 3967) := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hR,_⟩ := c
    exact hR
  have sevenIn := (candidate_data c).2.1
  have tab : (31::compulsoryGroups.flatten).all (fun p =>
    decide (p∈seven ∨ p∈({7933,8191,16381,19423,63463}:Finset ℕ)))=true := by decide
  have sm (p : ℕ) (hp : p∈31::compulsoryGroups.flatten) : p∈simple n :=
    (of_decide_eq_true (List.all_eq_true.mp tab p hp)).elim (fun h => sevenIn h) (fun h => extra h)
  exact ⟨oddR,sm⟩

/-- In the upstream fixed branch, the binary row accounts for exactly one
of the five exterior units. The remaining four come from exterior simple rows. -/
theorem layer_four_external_simple_four {n m w : ℕ} (c : n∈candidates)
    (ha : padicValNat 2 n = 2^4*m) (hm : Odd m)
    (hs : ∀ q, q∈({3967,w,65537} : Finset ℕ) ↔ q.Prime ∧ q≠2 ∧ q^2∣n)
    (hw : w∈([20809,21031,22531,23011,24391] : List ℕ))
    (extra : ({7933,8191,16381,19423,63463} : Finset ℕ) ⊆ simple n) :
    4 ≤ ∑ p∈simple n \ inside n 65537,k 65537 p := by
  obtain ⟨oddR,sm⟩ := fixed_simple_data c extra
  have five := fixed_exterior_five c hs hw oddR sm
  have total := Erdos1052LayerCuts.layer_four_simple_balance c ha hm hs hw
  change (∑ p∈simple n,k 65537 p)+1=n.factorization 65537 at total
  have split := Finset.sum_sdiff (simpleVisits_subset n 65537) (f:=k 65537)
  change (∑ p∈simple n \ inside n 65537,k 65537 p)+(∑ p∈inside n 65537,k 65537 p)=_ at split
  omega


set_option maxRecDepth 16000 in
set_option maxHeartbeats 1000000 in
/-- One and the same supplier is exterior and above the square of the seed.
The low-height support screen is an explicit input from the fixed-window analysis. -/
theorem large_exterior_of_low_screen {n m w : ℕ} (c : n∈candidates)
    (ha : padicValNat 2 n = 2^4*m) (hm : Odd m)
    (hs : ∀ q, q∈({3967,w,65537} : Finset ℕ) ↔ q.Prime ∧ q≠2 ∧ q^2∣n)
    (hw : w∈([20809,21031,22531,23011,24391] : List ℕ))
    (extra : ({7933,8191,16381,19423,63463} : Finset ℕ) ⊆ simple n)
    (screen : ∀ p∈simple n, p≤65537^2 → 65537∣p+1 →
      p∈({262147,1073758207,4159764463,4295032831} : Finset ℕ)) :
    ∃ p∈simple n, p∉inside n 65537 ∧ 65537^2<p ∧ 65537∣p+1 := by
  classical
  let T := inside n 65537
  let E := simple n \ T
  let D := E.filter (fun p => 0<k 65537 p)
  let W : Finset ℕ := {262147,1073758207,4159764463,4295032831}
  have zp := ((hs 65537).mp (by simp)).1
  by_contra no
  have data (p : ℕ) (hp : p∈D) : p∈W ∧ k 65537 p=1 := by
    obtain ⟨pe,hit⟩ := Finset.mem_filter.mp hp
    obtain ⟨ps,po⟩ := Finset.mem_sdiff.mp pe
    have dv := (zp.pow_dvd_iff_le_factorization (by omega : p+1≠0)).mpr (show 1≤k 65537 p from hit)
    rw [pow_one] at dv
    have low : p≤65537^2 := le_of_not_gt (fun high => no ⟨p,ps,po,high,dv⟩)
    have listed := screen p ps low dv
    refine ⟨listed,?_⟩
    have below : p+1<65537^2 := by
      simp only [Finset.mem_insert,Finset.mem_singleton] at listed
      rcases listed with rfl | rfl | rfl | rfl <;> decide
    by_contra! notOne
    have sq := (zp.pow_dvd_iff_le_factorization (by omega : p+1≠0)).mpr (show 2≤k 65537 p by omega)
    exact below.not_ge (Nat.le_of_dvd (Nat.succ_pos _) sq)
  have sub : D⊆W := fun p hp => (data p hp).1
  have eq : (∑ p∈E,k 65537 p)=D.card := by
    have same : (∑ p∈D,k 65537 p)=∑ p∈E,k 65537 p := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro p pe miss
      by_contra! nz
      exact miss (Finset.mem_filter.mpr ⟨pe,by omega⟩)
    rw [←same]
    calc
      _ = ∑ _p∈D,(1:ℕ) := Finset.sum_congr rfl (fun p hp => (data p hp).2)
      _ = D.card := by simp
  have four := layer_four_external_simple_four c ha hm hs hw extra
  change 4≤∑ p∈E,k 65537 p at four
  rw [eq] at four
  have wc : W.card=4 := by decide
  have all : D=W := Finset.eq_of_subset_of_card_le sub (by rw [wc]; exact four)
  have ext : exterior n=5 := by
    have bal := Erdos1052LayerCuts.layer_four_simple_balance c ha hm hs hw
    change (∑ p∈simple n,k 65537 p)+1=n.factorization 65537 at bal
    have split := Finset.sum_sdiff (simpleVisits_subset n 65537) (f:=k 65537)
    change (∑ p∈E,k 65537 p)+(∑ p∈T,k 65537 p)=_ at split
    change n.factorization 65537-(∑ p∈T,k 65537 p)=5
    rw [all,wc] at eq
    omega
  have bad : 262147∈D := by rw [all]; decide
  obtain ⟨ps,po⟩ := Finset.mem_sdiff.mp (Finset.mem_filter.mp bad).1
  obtain ⟨oddR,sm⟩ := fixed_simple_data c extra
  exact (by decide : ¬292897<262147) (five_exterior_prime_cut c hs hw oddR sm ext ps po (by decide))

end Erdos1052FixedForestGain
