import H2TerminalSuppliers
import H2CofactorSupport
namespace Erdos1052H2Path
open Erdos1052H2Supply Erdos1052H2Supply.Support Erdos1052H2SeedForest
set_option maxRecDepth 30000
set_option maxHeartbeats 700000
local instance : Fact (Nat.Prime 3967) := ⟨by decide⟩
theorem sup_even (u : ℕ) {f : ℕ} (ev : Even f) : ¬3967∣u^f+1 := by
  intro dv
  obtain ⟨k,h⟩ := ev
  have zn := (ZMod.natCast_eq_zero_iff _ _).mpr dv
  push_cast at zn
  rw [h,pow_add,←sq] at zn
  exact (by decide : ¬3967%4≠3) (ZMod.mod_four_ne_three_of_sq_eq_neg_one (y:=((u:ZMod 3967)^k)) (by linear_combination zn))


/-- Distinct odd suppliers inject into the positive half-shifts. Legendre's
factorial estimate bounds their entire R valuation in terms of the largest. -/
theorem odd_R_supplier_capacity {S : Finset ℕ} {X : ℕ} (od : ∀ p∈S, Odd p) (bound : ∀ p∈S, p≤X) :
    7932 * (∑ p ∈ S,(p+1).factorization 3967) ≤ X+1 := by
  classical
  let half := fun p : ℕ => (p+1)/2
  have evenAt {p} (h : p∈S) : Even (p+1) := by
    exact (od p h).add_one
  have twice {p} (h : p∈S) : 2*half p=p+1 := by
    have dv := even_iff_two_dvd.mp (evenAt h)
    dsimp [half]
    omega
  have inj : Set.InjOn half (↑S:Set ℕ) := by
    intro x hx y hy eq
    have h₁ := twice hx
    have h₂ := twice hy
    omega
  let M := (X+1)/2
  have sub : S.image half ⊆ Finset.Ico 1 (M+1) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    have b := bound x hx
    have hi := twice hx
    apply Finset.mem_Ico.mpr
    dsimp [M]
    omega
  have halfpos {p} (h : p∈S) : half p ≠ 0 := by have := twice h; omega
  have equ : (∑ p∈S,(p+1).factorization 3967) =
      ∑ p∈S.image half,p.factorization 3967 := by
    rw [Finset.sum_image inj]
    apply Finset.sum_congr rfl
    intro x hx
    rw [←twice hx,Nat.factorization_mul (by decide) (halfpos hx),Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬3967∣2),zero_add]
  have full : (∑ x∈Finset.Ico 1 (M+1),x.factorization 3967) = M.factorial.factorization 3967 := by
    rw [←Finset.prod_Ico_id_eq_factorial M,Nat.factorization_prod_apply
       (fun x h => by have := (Finset.mem_Ico.mp h).1; omega)]
  have tot := (Finset.sum_le_sum_of_subset (f:=fun x:ℕ => x.factorization 3967) sub).trans_eq full
  have bound' := Nat.factorization_factorial_le_div_pred (by decide : Nat.Prime 3967) M
  rw [←equ] at tot
  change M.factorial.factorization 3967 ≤ M/3966 at bound'
  change 7932*(∑ p∈S,(p+1).factorization 3967) ≤ X+1
  have small := tot.trans bound'
  change (∑ p∈S,(p+1).factorization 3967) ≤ ((X+1)/2)/3966 at small
  omega

/-- The affine identity forces more than a/12 units of R outside the selected
path. This estimate only needs arithmetic of the recorded coefficients. -/
theorem ActualCoefficients.R_outside_deficit {n z q r L c₀ d A J : ℕ} {cs : List ℕ}
    (cert : ActualCoefficients n z q r 3967 L cs c₀ d A J) (seed : z=2^n.factorization 2+1) :
    n.factorization 2 < 12*(n.factorization 3967-A.factorization 3967) := by
  have lb := cert.bounds
  have four := Nat.mul_le_mul_right J cert.initial_ge
  have ap : 0<A := by omega
  have jp : J≠0 := by rintro rfl; simp at lb; omega
  have eq := cert.additive
  rw [seed,Nat.mul_add,Nat.mul_one] at eq
  have gap : A*2^(n.factorization 2)<3967^(n.factorization 3967) := by omega
  let m := A.factorization 3967
  let e := n.factorization 3967
  have rm : 3967^m ≤ A := Nat.le_of_dvd ap (Nat.ordProj_dvd A 3967)
  have upper := (Nat.mul_le_mul_right (2^n.factorization 2) rm).trans_lt gap
  have pos : 0<2^n.factorization 2 := by positivity
  have me : m ≤ e := by
    by_contra! bad
    have x := Nat.pow_le_pow_right (by decide : 0<3967) bad.le
    change 3967^m * 2^n.factorization 2 < 3967^e at upper
    exact (Nat.not_le_of_lt upper) (x.trans (Nat.le_mul_of_pos_right _ pos))
  have fac : 3967^e=3967^m * 3967^(e-m) := by rw [←pow_add, Nat.add_sub_of_le me]
  change 3967^m * 2^n.factorization 2 < 3967^e at upper
  rw [fac] at upper
  have large := Nat.lt_of_mul_lt_mul_left upper
  have power := Nat.pow_le_pow_left (by decide : 3967≤2^12) (e-m)
  rw [←pow_mul] at power
  exact (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (large.trans_le power)

/-- With even exponent at w the exact R supply outside the entire prime path
exceeds a/12. Some simple donor there has x+1 > 661 a and its row supplies R.
No such donor is a direct factor of the R row. At d = 3968 it also avoids r+1. -/
theorem ActualCoefficients.R_supplier_off_path {n w z q r L c₀ d A J : ℕ} {cs : List ℕ}
    (cert : ActualCoefficients n z q r 3967 L cs c₀ d A J)
    (cand : n∈Erdos1052H2Audit.candidates)
    (hS : ∀ p, p∈({3967,w,z}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (zm : z%3=2) (seed : z=2^n.factorization 2+1)
    (qs : q∈simple n) (evenf : Even (n.factorization w)) :
    ∃ T : Finset ℕ, PathVertices n q r cs T ∧
      (∑ x∈simpleRSuppliers n \ T,(x+1).factorization 3967) =
        n.factorization 3967-A.factorization 3967 ∧
      ∃ x∈simple n, x∉T ∧ 3967∣x+1 ∧ ¬x∣3967^n.factorization 3967+1 ∧
        (d=3968 → ¬x∣r+1) ∧
        7932*(n.factorization 3967-A.factorization 3967) ≤ x+1 ∧ 661*n.factorization 2 < x+1 := by
  classical
  have perf := (candidate_data cand).1
  obtain ⟨_,_,rSq⟩ := (hS 3967).mp (by simp)
  have rp : Nat.Prime 3967 := by decide
  have rn := Nat.mem_primeFactors.mpr ⟨rp,(dvd_pow_self _ (by decide : 2≠0)).trans rSq,perf.2.ne'⟩
  have rm := (rp.pow_dvd_iff_le_factorization perf.2.ne').mp rSq
  obtain ⟨T,tr,_,_,ts,rnt,rows,_⟩ := cert.supplier_rows cand qs rn rm
  have ledger := R_supply_balance cand hS zm seed
  rw [Nat.factorization_eq_zero_of_not_dvd (sup_even w evenf),zero_add] at ledger
  let S := simpleRSuppliers n
  let val := fun p : ℕ => (p+1).factorization 3967
  obtain ⟨zp,_,_⟩ := (hS z).mp (by simp)
  have nz : ¬3967∣z := by intro d; have hh := (Nat.prime_dvd_prime_iff_eq rp zp).mp d; clear * - hh zm; omega
  have non {p} (hp : p∈T) : ¬3967 ∣ p := by
    intro dd
    have pp := Nat.prime_of_mem_primeFactors (mem_simple (ts hp)).1
    have eq := (Nat.prime_dvd_prime_iff_eq rp pp).mp dd
    exact rnt (eq.symm ▸ hp)
  have notProd : ¬3967∣∏ p∈T,p := by
    intro dd
    obtain ⟨p,hp,d⟩ := (rp.prime.dvd_finsetProd_iff _).mp dd
    exact non hp d
  have rc := congrArg (fun m:ℕ => m.factorization 3967) rows
  have ap : A≠0 := by have bd := cert.bounds; clear * - bd; omega
  have pro : (∏ p∈T,p)≠0 := Finset.prod_ne_zero_iff.mpr (fun p hp => (Nat.prime_of_mem_primeFactors (mem_simple (ts hp)).1).ne_zero)
  have nod : ¬3967∣1+3967^n.factorization 3967 := by
    have dv := dvd_pow_self 3967 (by clear * - rm; omega : n.factorization 3967 ≠ 0)
    clear * - dv
    omega
  change (∏ p ∈ insert 3967 T,(1+p^n.factorization p)).factorization 3967 =
    (A*z*∏ p∈T,p).factorization 3967 at rc
  rw [Nat.factorization_mul (mul_ne_zero ap zp.ne_zero) pro,Finsupp.add_apply,
    Nat.factorization_mul ap zp.ne_zero,Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd nz,Nat.factorization_eq_zero_of_not_dvd notProd,
    add_zero,add_zero,Nat.factorization_prod_apply (fun p _ => by positivity),
    Finset.sum_insert rnt,Nat.factorization_eq_zero_of_not_dvd nod,zero_add] at rc
  have tsh : ∑ p∈T,val p = A.factorization 3967 := by
    rw [←rc]
    apply Finset.sum_congr rfl
    intro p hp; simp [val,(mem_simple (ts hp)).2.2,Nat.add_comm]
  have ineq : ∑ p∈S∩T,val p = ∑ p∈T,val p := by
    apply Finset.sum_subset Finset.inter_subset_right
    intro p pt no
    have nd : ¬3967∣p+1 := fun d => no (Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨ts pt,d⟩,pt⟩)
    exact Nat.factorization_eq_zero_of_not_dvd nd
  have un : S \ (S∩T) = S \ T := by
    ext p
    simp only [Finset.mem_sdiff,Finset.mem_inter]
    constructor
    · rintro ⟨ha,hb⟩
      exact ⟨ha,fun ht => hb ⟨ha,ht⟩⟩
    · rintro ⟨ha,hb⟩
      exact ⟨ha,fun ht => hb ht.2⟩
  have split := Finset.sum_sdiff (f:=val) (show S∩T ⊆ S from Finset.inter_subset_left)
  rw [un,ineq,tsh] at split
  change n.factorization 3967=∑ p∈S,val p at ledger
  have mass : (∑ p∈S \ T,val p) = n.factorization 3967 - A.factorization 3967 := by clear * - split ledger; omega
  have low := cert.R_outside_deficit seed
  have ne : (S \ T).Nonempty := by
    by_contra! em
    rw [em,Finset.sum_empty] at mass
    clear * - mass low
    omega
  let x := (S \ T).max' ne
  obtain ⟨xs,xn⟩ := Finset.mem_sdiff.mp (Finset.max'_mem _ ne)
  obtain ⟨simpleX,supply⟩ := Finset.mem_filter.mp xs
  have candCopy := cand
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,oddR,_⟩ := candCopy
  have info := mem_simple simpleX
  have cap := odd_R_supplier_capacity (S:=S \ T) (X:=x) (fun p h => by
    have si := mem_simple (Finset.mem_filter.mp (Finset.mem_sdiff.mp h).1).1
    exact (Nat.prime_of_mem_primeFactors si.1).odd_of_ne_two si.2.1)
    (fun p h => Finset.le_max' _ p h)
  change 7932*(∑ p∈S \ T,val p)≤x+1 at cap
  rw [mass] at cap
  refine ⟨T,tr,mass,x,simpleX,xn,supply,fun d => ?_,
    fun hd d => cert.no_child_supplies_R cand hd d supply,cap,by clear * - low cap; omega⟩
  · exact (odd_row_no_return rp (by decide) (Nat.prime_of_mem_primeFactors info.1) info.2.1 oddR d).2 supply

#print axioms ActualCoefficients.R_supplier_off_path
#print axioms ActualCoefficients.R_outside_deficit

end Erdos1052H2Path
