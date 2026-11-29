import H2TerminalNorm
import Mathlib.Data.Nat.Choose.Factorization

namespace Erdos1052H2Path
set_option maxRecDepth 30000
set_option maxHeartbeats 1000000

open Erdos1052H2Supply Erdos1052H2Supply.Support Erdos1052H2SeedForest
local instance : Fact (Nat.Prime 3967) := ⟨by norm_num⟩

private theorem nonsupply {u : ℕ} (qr : legendreSym 3967 (u:ℤ)=1) : ¬3967 ∣ u+1 := by
  intro dv
  have zn := (ZMod.natCast_eq_zero_iff _ _).mpr dv
  push_cast at zn
  have h : (u:ZMod 3967) = -1 := by linear_combination zn
  have h' : legendreSym 3967 (u:ℤ)=legendreSym 3967 (-1) := by
    unfold legendreSym
    push_cast
    rw [h]
  rw [legendreSym.at_neg_one (by decide)] at h'
  rw [qr] at h'
  norm_num at h'

private theorem even_nonsupply (u : ℕ) {f : ℕ} (ev : Even f) : ¬3967∣u^f+1 := by
  intro dv
  obtain ⟨k,h⟩ := ev
  have zn := (ZMod.natCast_eq_zero_iff _ _).mpr dv
  push_cast at zn
  rw [h,pow_add,←sq] at zn
  exact (by decide : ¬3967%4≠3) (ZMod.mod_four_ne_three_of_sq_eq_neg_one (y:=((u:ZMod 3967)^k)) (by linear_combination zn))


/-- For a prime B congruent to 3 mod 4, an odd prime of an odd-exponent B row
is a quadratic residue modulo B. In particular it cannot supply B back. -/
theorem odd_row_no_return {B p f : ℕ} (bp : B.Prime) (b3 : B%4=3)
    (pp : p.Prime) (p2 : p≠2) (fo : Odd f) (dv : p∣B^f+1) :
    @legendreSym B ⟨bp⟩ (p:ℤ)=1 ∧ ¬B∣p+1 := by
  let : Fact p.Prime := ⟨pp⟩
  let : Fact B.Prime := ⟨bp⟩
  obtain ⟨k,hk⟩ := fo
  have row := (ZMod.natCast_eq_zero_iff _ _).mpr dv
  push_cast at row
  rw [hk,pow_succ,pow_mul] at row
  have bn : (B:ZMod p) ≠ 0 := by
    intro bad
    simp [bad] at row
  have neg : ((-(B:ℤ):ℤ):ZMod p) ≠ 0 := by simpa using bn
  have form := legendreSym.eq_one_of_sq_sub_mul_sq_eq_zero (a:=-(B:ℤ)) neg
    (pow_ne_zero k bn) (x:=(1:ZMod p)) (by push_cast; linear_combination row)
  rw [legendreSym.at_neg p2, ZMod.χ₄_eq_neg_one_pow ((Nat.Prime.mod_two_eq_one_iff_ne_two pp).mpr p2)] at form
  have reci := legendreSym.quadratic_reciprocity' (p:=p) (q:=B) p2 (by omega)
  have bhalf : Odd (B/2) := by exact ⟨B/4,by omega⟩
  rw [Nat.mul_comm,pow_mul,bhalf.neg_one_pow] at reci
  have split := reci.trans form
  refine ⟨split,?_⟩
  intro div
  have zz := (ZMod.natCast_eq_zero_iff _ _).mpr div
  push_cast at zz
  have eq : (p:ZMod B) = -1 := by linear_combination zz
  have val : legendreSym B (p:ℤ)=legendreSym B (-1) := by
    unfold legendreSym
    push_cast
    rw [eq]
  rw [split,legendreSym.at_neg_one (by omega),ZMod.χ₄_nat_three_mod_four b3] at val
  omega

/-- Every divisor of the terminal's shift has a shift coprime to R. -/
theorem ActualCoefficients.no_child_supplies_R {n z q r L c₀ d A J : ℕ} {cs : List ℕ}
    (cert : ActualCoefficients n z q r 3967 L cs c₀ d A J)
    (cand : n∈Erdos1052H2Audit.candidates) (hd : d=3968) {x : ℕ} (xd : x∣r+1) :
    ¬3967∣x+1 := nonsupply (cert.R_terminal_norm cand hd x xd)

/-- If w supplies R, w cannot divide the terminal shift; the implication
holds even when the actual exponent at w has no prescribed parity. -/
theorem ActualCoefficients.no_mutual_supply_at_shift {n z q r L c₀ d A J w f : ℕ} {cs : List ℕ}
    (cert : ActualCoefficients n z q r 3967 L cs c₀ d A J)
    (cand : n∈Erdos1052H2Audit.candidates) (hd : d=3968) (wd : w∣r+1) :
    ¬3967∣w^f+1 := by
  apply nonsupply
  rw [Nat.cast_pow]
  change (legendreSym.hom 3967) ((w:ℤ)^f)=1
  rw [map_pow]
  change legendreSym 3967 (w:ℤ)^f=1
  simp [cert.R_terminal_norm cand hd w wd]

/-- The simple primes that actually supply a positive multiplicity to R. -/
def simpleRSuppliers (n : ℕ) : Finset ℕ := (simple n).filter (fun p => 3967∣p+1)

theorem R_supply_balance {n w z : ℕ} (cand : n∈Erdos1052H2Audit.candidates)
    (hS : ∀ p, p∈({3967,w,z}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (zm : z%3=2) (seed : z=2^n.factorization 2+1) :
    n.factorization 3967 = (w^n.factorization w+1).factorization 3967 +
      ∑ p ∈ simpleRSuppliers n, (p+1).factorization 3967 := by
  classical
  obtain ⟨perf,_,_,zdata⟩ := candidate_data cand
  obtain ⟨wp,w2,wsq⟩ := (hS w).mp (by simp)
  obtain ⟨zp,z2,zsq⟩ := (hS z).mp (by simp)
  have ev := (zdata z zp z2 zsq zm).2.2
  have wm := Nat.mem_primeFactors.mpr ⟨wp,(dvd_pow_self _ (by decide : 2≠0)).trans wsq,perf.2.ne'⟩
  let F := fun p : ℕ => (1+p^n.factorization p).factorization 3967
  have tot := congrArg (fun m : ℕ => m.factorization 3967) perf.1
  change (∏ p ∈ n.primeFactors, (1+p^n.factorization p)).factorization 3967 = _ at tot
  rw [Nat.factorization_prod (fun _ _ => by omega), Finsupp.finsetSum_apply,
    Nat.factorization_mul (by decide) perf.2.ne',Finsupp.add_apply] at tot
  have two : (2:ℕ).factorization 3967=0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
  rw [two,zero_add] at tot
  change (∑ p ∈ n.primeFactors, F p) = n.factorization 3967 at tot
  rw [←tot, ←Finset.add_sum_erase _ _ wm]
  change F w + _ = _ + _
  rw [show F w=(w^n.factorization w+1).factorization 3967 by simp [F,Nat.add_comm]]
  apply congrArg (fun x : ℕ => (w^n.factorization w+1).factorization 3967+x)
  have sub : simpleRSuppliers n ⊆ n.primeFactors.erase w := by
    intro p hp
    have s := (Finset.mem_filter.mp hp).1
    refine Finset.mem_erase.mpr ⟨?_,(mem_simple s).1⟩
    rintro rfl
    have high := (wp.pow_dvd_iff_le_factorization perf.2.ne').mp wsq
    have one := (mem_simple s).2.2
    omega
  have red : (∑ p ∈ simpleRSuppliers n,F p) = ∑ p ∈ n.primeFactors.erase w,F p := by
    apply Finset.sum_subset sub
    intro p hp out
    obtain ⟨nw,pn⟩ := Finset.mem_erase.mp hp
    by_cases s : p∈simple n
    · have nd : ¬3967∣p+1 := fun d => out (Finset.mem_filter.mpr ⟨s,d⟩)
      simpa [F,(mem_simple s).2.2,Nat.add_comm] using Nat.factorization_eq_zero_of_not_dvd nd
    by_cases p2 : p=2
    · subst p
      have zn : ¬3967∣z := by
        intro dz
        have h := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3967) zp).mp dz
        omega
      change (1+2^n.factorization 2).factorization 3967=0
      rw [Nat.add_comm,←seed]
      exact Nat.factorization_eq_zero_of_not_dvd zn
    have pr := Nat.prime_of_mem_primeFactors pn
    have set : p∈({3967,w,z}:Finset ℕ) := by
      by_contra ns
      exact s (simple_of_dvd perf.2.ne' hS pr p2 (Nat.dvd_of_mem_primeFactors pn) ns)
    simp only [Finset.mem_insert,Finset.mem_singleton] at set
    rcases set with rfl|bad|rfl
    · apply Nat.factorization_eq_zero_of_not_dvd
      have pos := (Nat.prime_of_mem_primeFactors pn).factorization_pos_of_dvd perf.2.ne' (Nat.dvd_of_mem_primeFactors pn)
      have dv := dvd_pow_self 3967 (Nat.ne_of_gt pos)
      omega
    · exact (nw bad).elim
    · simpa [F,Nat.add_comm] using Nat.factorization_eq_zero_of_not_dvd (even_nonsupply p ev)
  rw [←red]
  apply Finset.sum_congr rfl
  intro q hq
  have qs := (Finset.mem_filter.mp hq).1
  simp [F,(mem_simple qs).2.2,Nat.add_comm]


/-- Distinct odd suppliers inject into the positive half-shifts. Legendre's
factorial estimate bounds their entire R valuation in terms of the largest. -/
theorem simple_R_supplier_capacity {n X : ℕ} (bound : ∀ p∈simpleRSuppliers n, p≤X) :
    7932 * (∑ p ∈ simpleRSuppliers n,(p+1).factorization 3967) ≤ X+1 := by
  classical
  let S := simpleRSuppliers n
  let half := fun p : ℕ => (p+1)/2
  have evenAt {p} (h : p∈S) : Even (p+1) := by
    have ps := mem_simple (Finset.mem_filter.mp h).1
    exact ((Nat.prime_of_mem_primeFactors ps.1).odd_of_ne_two ps.2.1).add_one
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

/-- In the small terminal alternative, any actual simple R-supplier is
outside the shift of r, and the global ledger gives a large such supplier
whenever the w-row leaves a positive deficit. -/
theorem ActualCoefficients.large_R_supplier {n w z q r L c₀ d A J : ℕ} {cs : List ℕ}
    (cert : ActualCoefficients n z q r 3967 L cs c₀ d A J)
    (cand : n∈Erdos1052H2Audit.candidates) (hd : d=3968)
    (hS : ∀ p, p∈({3967,w,z}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (zm : z%3=2) (seed : z=2^n.factorization 2+1)
    (deficit : (w^n.factorization w+1).factorization 3967 < n.factorization 3967) :
    ∃ x∈simple n, 3967∣x+1 ∧ ¬x∣r+1 ∧
      7932*(n.factorization 3967 - (w^n.factorization w+1).factorization 3967) ≤ x+1 := by
  classical
  have ledger := R_supply_balance cand hS zm seed
  have ne : (simpleRSuppliers n).Nonempty := by
    by_contra! neg
    rw [neg,Finset.sum_empty] at ledger
    omega
  let x := (simpleRSuppliers n).max' ne
  have xin : x∈simpleRSuppliers n := Finset.max'_mem _ _
  obtain ⟨ps,shift⟩ := Finset.mem_filter.mp xin
  have bound := simple_R_supplier_capacity (n:=n) (X:=x) (fun p hp => Finset.le_max' (simpleRSuppliers n) p hp)
  refine ⟨x,ps,shift,fun h => cert.no_child_supplies_R cand hd h shift,?_⟩
  change _ ≤ x+1 at bound
  omega

#print axioms odd_row_no_return
#print axioms ActualCoefficients.no_child_supplies_R
#print axioms ActualCoefficients.no_mutual_supply_at_shift
#print axioms R_supply_balance
#print axioms simple_R_supplier_capacity
#print axioms ActualCoefficients.large_R_supplier

end Erdos1052H2Path
