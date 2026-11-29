import H2RTerminalGap
import H2CofactorSieve
import H2CofactorBudget
import H2SquarefreeShift

namespace Erdos1052H2Path

open Erdos1052H2Supply Erdos1052H2Supply.Support Erdos1052H2SeedForest
open Erdos1052H2Sieve

set_option maxRecDepth 24000
set_option maxHeartbeats 700000

def tested : List ℕ :=
  Erdos1052MixedCandidates.survivors ++ [3,5,7,19,31,223,607,7933,8191,16381,19423]

private def passes (p e : ℕ) : Bool :=
  if p ∣ 3968 then true else if e ≤ 3 then true
  else if (3967^e + 1) % p = 0 then decide (p = 28219 ∧ e = 4703) else true

private theorem table : tested.all (fun p => (p-1).primeFactorsList.all (passes p)) = true := by
  decide +kernel

/-- For prime e > 3, the 125 possible w and the eleven small simple
labels admit just one nontrivial occurrence in the primitive R row. -/
theorem screened_R_prime {p e : ℕ} (pp : p.Prime) (pe : e.Prime) (large : 3 < e)
    (odd : Odd e) (row : p ∣ 3967^e+1) (away : ¬p ∣ 3968) (tested_p : p ∈ tested) :
    p = 28219 ∧ e = 4703 := by
  have ord := R_cofactor_order pp pe odd row away
  have de : e ∣ p-1 := (dvd_mul_left _ 2).trans ord
  have ed : e ∈ (p-1).primeFactorsList :=
    (Nat.mem_primeFactorsList_iff_dvd (by have := pp.two_le; omega) pe).mpr de
  have ok := List.all_eq_true.mp (List.all_eq_true.mp table p tested_p) e ed
  simp only [passes,if_neg away,if_neg (Nat.not_le.mpr large), Nat.mod_eq_zero_of_dvd row,
    if_true, decide_eq_true_eq] at ok
  exact ok

/-- Exponent, seed size, and repeated-base classification for the mixed R row. -/
theorem mixed_R_parameters {n w z : ℕ} (cand : n ∈ Erdos1052H2Audit.candidates)
    (hs : ∀ p, p ∈ ({3967,w,z} : Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (zm : z%3=2) : Odd (n.factorization 3967) ∧ 3<n.factorization 3967 ∧
    ¬31 ∣ n.factorization 3967 ∧ ¬3 ∣ n.factorization 3967 ∧
    3968<z ∧ w ∈ Erdos1052MixedCandidates.survivors := by
  obtain ⟨perf,_,_⟩ := candidate_data cand
  obtain ⟨hn,_,S,hS,hadm,hcap,_,h3,h5,h7,h19,hN,h16,h64,h31,hsmall,h607,h223,_,h991,_,_,
    hR,ho,h31e,_,h31source,el,hx,hlo,hhi,hgap,_⟩ := cand
  have no3 := Erdos1052H2Supply.three_not_dvd_3967 perf.2.ne' perf.1 hS
    (fun p h pr => (hgap p h pr).1) hR ho h31source
  have ne : n.factorization 3967 ≠ 3 := fun e => no3 (e ▸ dvd_rfl)
  obtain ⟨_,_,zz,ww,mem,eq,_,_,_,wwl,_,_,wwm,_⟩ := Erdos1052H2Finite.classified perf
    hS hadm hcap h3 h5 h7 h19 h31 h223 h607 hN h16 h64 hsmall h991 hx hlo hhi hgap h31source
  have sm : ww ∈ S := by rw [eq]; simp
  have cm := (hs ww).mpr ((hS ww).mp sm)
  simp only [Finset.mem_insert,Finset.mem_singleton] at cm
  have eqw : ww = w := by
    rcases cm with h|h|h
    · exact False.elim ((by decide : ¬15292≤3967) (h ▸ wwl))
    · exact h
    · have impossible : 2=1 := zm.symm.trans (h ▸ wwm)
      exact False.elim ((by decide : 2≠1) impossible)
  have zs := (hS z).mpr ((hs z).mp (by simp))
  have zr : z ≠ 3967 := by rintro rfl; norm_num at zm
  exact ⟨ho,lt_of_le_of_ne el ne.symm,h31e,no3,
    lt_of_lt_of_le (by decide : 3968<7756) (hgap z zs zr).1,eqw ▸ mem⟩

private theorem residual_away {e s r p : ℕ} (he : Odd e) (h31 : ¬31 ∣ e)
    (eq : 3967^e+1 = (3968*s)*r) (pp : p.Prime) (ps : p ∣ s) : ¬p ∣ 3968 := by
  obtain ⟨N,hn,hm⟩ := R_geometric_cofactor he
  have nn : N=s*r := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<3968)
    rw [←hn,eq,Nat.mul_assoc]
  have pn : p∣N := nn ▸ dvd_mul_of_dvd_left ps _
  intro bad
  have pe := (hm.dvd_iff bad).mp pn
  change p ∣ 2^7*31 at bad
  rcases pp.dvd_mul.mp bad with h|h
  · have p2 := (Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp (pp.dvd_of_dvd_pow h)
    exact he.not_two_dvd_nat (p2 ▸ pe)
  · have p31 := (Nat.prime_dvd_prime_iff_eq pp (by decide : Nat.Prime 31)).mp h
    exact h31 (p31 ▸ pe)

/-- Every prime in the quotient remaining after removing the compulsory 3968
has order constraint 6e. Its only possible repeated value is explicitly identified. -/
theorem ActualCoefficients.R_residual_prime {n w z q r L c₀ d A J s p : ℕ} {cs : List ℕ}
    (cert : ActualCoefficients n z q r 3967 L cs c₀ d A J)
    (cand : n ∈ Erdos1052H2Audit.candidates)
    (hs : ∀ p, p ∈ ({3967,w,z} : Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (wm : w%3=1) (zm : z%3=2) (hz : z=2^n.factorization 2+1)
    (eprime : (n.factorization 3967).Prime) (ds : d=3968*s)
    (pp : p.Prime) (ps : p∣s) :
    6*n.factorization 3967 ∣ p-1 ∧ p ∣ A ∧
    ((p=w ∧ w=28219 ∧ n.factorization 3967=4703) ∨
      (p ∈ simpleCofactors n A ∧ 30582 ≤ p ∧ ¬p^2 ∣ s)) := by
  obtain ⟨perf,sevenS,_⟩ := candidate_data cand
  obtain ⟨ho,large,no31,no3,zl,wlist⟩ := mixed_R_parameters cand hs zm
  have row := cert.terminal_eq
  rw [ds] at row
  have away := residual_away ho no31 row pp ps
  have p2 : p ≠ 2 := fun eq => away (eq ▸ (by decide : 2∣3968))
  have pd : p ∣ d := ds ▸ dvd_mul_of_dvd_right ps _
  have pa : p ∣ A := cert.product ▸ dvd_mul_of_dvd_left pd _
  have shifted : p ∣ 3967^(n.factorization 3967)+1 := cert.terminal_eq ▸ dvd_mul_of_dvd_left pd _
  have ord := R_cofactor_order pp eprime ho shifted away
  have combine (pm : p%3=1) : 6*n.factorization 3967 ∣ p-1 := by
    have d3 : 3∣p-1 := by omega
    have cp : Nat.Coprime 3 (2*n.factorization 3967) :=
      (show Nat.Prime 3 by decide).coprime_iff_not_dvd.mpr
        (fun h => no3 (((show Nat.Prime 3 by decide).dvd_mul.mp h).resolve_left (by decide)))
    simpa [← Nat.mul_assoc] using cp.mul_dvd_of_dvd_of_dvd d3 ord
  by_cases pw : p = w
  · have t : p ∈ tested := List.mem_append_left _ (pw ▸ wlist)
    obtain ⟨pe,ee⟩ := screened_R_prime pp eprime large ho shifted away t
    exact ⟨combine (pw ▸ wm),pa,Or.inl ⟨pw,pw ▸ pe,ee⟩⟩
  obtain ⟨Rp,R2,Rss⟩ := (hs 3967).mp (by simp)
  obtain ⟨zp,_,_⟩ := (hs z).mp (by simp)
  have Rn : 3967 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Rp,(dvd_pow_self _ (by decide : 2≠0)).trans Rss,perf.2.ne'⟩
  have full := Finset.dvd_prod_of_mem (fun t => 1+t^n.factorization t) Rn
  rw [perf.1,Nat.add_comm 1] at full
  have cop := (Nat.coprime_two_left.mpr (pp.odd_of_ne_two p2)).symm
  have pn := cop.dvd_of_dvd_mul_left (shifted.trans full)
  have pR : p≠3967 := by
    rintro rfl
    have rr := dvd_pow_self 3967 eprime.ne_zero
    have d1 : 3967 ∣ 1 := (Nat.dvd_add_iff_left rr).mpr (by simpa only [Nat.add_comm] using shifted)
    exact (by decide : ¬3967∣1) d1
  have pz : p≠z := by
    rintro rfl
    exact Erdos1052FermatShallow.no_odd_source (r:=3967) zp hz (by decide) zl ho (by simpa [Nat.add_comm] using shifted)
  have simpleP := simple_of_dvd perf.2.ne' hs pp p2 pn (by simp [pR,pw,pz])
  have bound : 30582 ≤ p := by
    by_contra! low
    have ht := simple_below cand p simpleP low
    have tm : p ∈ tested := by
      apply List.mem_append_right
      simpa only [smallSimple,seven,extra,Finset.mem_union,Finset.mem_insert,
        Finset.mem_singleton,List.mem_cons,List.not_mem_nil,or_false,or_assoc] using ht
    have eqp := (screened_R_prime pp eprime large ho shifted away tm).1
    simp only [smallSimple,seven,extra,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at ht
    rw [eqp] at ht
    norm_num at ht
  have not7 : p ∉ seven := by
    intro h
    simp only [seven,Finset.mem_insert,Finset.mem_singleton] at h
    omega
  have pm := simple_mod_three perf sevenS simpleP (by omega) (by omega)
  refine ⟨combine pm,pa,Or.inr ⟨Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨simpleP,not7⟩,pa⟩,bound,?_⟩⟩
  intro square
  have sd : s ∣ 3967^(n.factorization 3967)+1 := by
    rw [row]; exact (dvd_mul_left _ _).trans (dvd_mul_right _ _)
  have squareN := (cop.pow_left 2).dvd_of_dvd_mul_left (square.trans (sd.trans full))
  have hle := (pp.pow_dvd_iff_le_factorization perf.2.ne').mp squareN
  rw [(mem_simple simpleP).2.2] at hle
  omega

/-- Even the exceptional repeated support prime occurs just once in this
fixed row. The exact residue is 28219 * 3054. -/
private theorem exceptional_residue : (3967^4703+1) % (28219^2) = 86180826 := by
  decide +kernel

theorem ActualCoefficients.R_residual_squarefree {n w z q r L c₀ d A J s : ℕ} {cs : List ℕ}
    (cert : ActualCoefficients n z q r 3967 L cs c₀ d A J)
    (cand : n ∈ Erdos1052H2Audit.candidates)
    (hs : ∀ p, p ∈ ({3967,w,z} : Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (wm : w%3=1) (zm : z%3=2) (hz : z=2^n.factorization 2+1)
    (eprime : (n.factorization 3967).Prime) (ds : d=3968*s) : Squarefree s := by
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro p pp sq'
  have sq : p^2 ∣ s := by simpa only [pow_two] using sq'
  have ps := (dvd_pow_self p (by decide : 2 ≠ 0)).trans sq
  rcases (cert.R_residual_prime cand hs wm zm hz eprime ds pp ps).2.2 with ex|simple
  · have sd : s ∣ 3967^(n.factorization 3967)+1 := by
      rw [cert.terminal_eq,ds]; exact (dvd_mul_left _ _).trans (dvd_mul_right _ _)
    have dv := sq.trans sd
    rw [ex.1,ex.2.1,ex.2.2] at dv
    have zero := Nat.mod_eq_zero_of_dvd dv
    rw [exceptional_residue] at zero
    exact (by decide : 86180826 ≠ 0) zero
  · exact simple.2.2 sq

/-- The complete odd cyclotomic component (3967^e+1)/3968 is squarefree,
including the terminal prime r removed from d. -/
theorem ActualCoefficients.R_cyclotomic_squarefree {n w z q r c₀ d A J : ℕ} {cs : List ℕ}
    (cert : ActualCoefficients n z q r 3967 3968 cs c₀ d A J)
    (cand : n ∈ Erdos1052H2Audit.candidates)
    (hs : ∀ p, p ∈ ({3967,w,z} : Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (wm : w%3=1) (zm : z%3=2) (hz : z=2^n.factorization 2+1)
    (qs : q ∈ simple n) (eprime : (n.factorization 3967).Prime) :
    Squarefree ((3967^(n.factorization 3967)+1)/3968) := by
  obtain ⟨s,ds⟩ := cert.terminal_multiple
  have sf := cert.R_residual_squarefree cand hs wm zm hz eprime ds
  have avoid := (cert.avoids_terminal cand hs qs (Or.inl ⟨rfl,rfl⟩)).1
  have rp := Nat.prime_of_mem_primeFactors (mem_simple (trace_cofactors qs cert.path).1).1
  have cop : r.Coprime s := rp.coprime_iff_not_dvd.mpr
    (fun h => avoid (ds ▸ dvd_mul_of_dvd_right h _))
  rw [cert.terminal_eq,ds,Nat.mul_assoc,Nat.mul_div_cancel_left _ (by decide : 0<3968)]
  exact (Nat.squarefree_mul cop.symm).mpr ⟨sf,rp.squarefree⟩

/-- Every residual prime, with just the possible exceptional value removed,
charges its own simple row exactly once against the binary valuation. -/
theorem ActualCoefficients.R_residual_binary_budget {n w z q r c₀ d A J s : ℕ} {cs : List ℕ}
    (cert : ActualCoefficients n z q r 3967 3968 cs c₀ d A J)
    (cand : n ∈ Erdos1052H2Audit.candidates)
    (hs : ∀ p, p ∈ ({3967,w,z} : Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (wm : w%3=1) (zm : z%3=2) (hz : z=2^n.factorization 2+1)
    (qs : q ∈ simple n) (eprime : (n.factorization 3967).Prime) (ds : d=3968*s) :
    let S := s.primeFactors.filter (fun p => ¬ (p = 28219 ∧ w = 28219 ∧ n.factorization 3967 = 4703))
    cs.length + 30 + ∑ p ∈ S, (p+1).factorization 2 ≤ n.factorization 2 := by
  classical
  dsimp only
  have sub : s.primeFactors.filter (fun p => ¬ (p = 28219 ∧ w = 28219 ∧ n.factorization 3967 = 4703)) ⊆
      simpleCofactors n A := by
    intro p mem
    obtain ⟨pf,ne⟩ := Finset.mem_filter.mp mem
    obtain ⟨pp,ps,_⟩ := Nat.mem_primeFactors.mp pf
    rcases (cert.R_residual_prime cand hs wm zm hz eprime ds pp ps).2.2 with ex|actual
    · exact False.elim (ne ⟨ex.1.trans ex.2.1,ex.2⟩)
    · exact actual.1
  have budget := cert.cofactor_path_budget (k:=7) cand hs zm hz qs (Or.inl ⟨rfl,rfl⟩)
    (by decide : 2^7∣3968)
  exact (Nat.add_le_add_left (Finset.sum_le_sum_of_subset (f:=fun p : ℕ => (p+1).factorization 2) sub) _).trans budget

/-- A nonminimal terminal multiplier is at least the product of 3968 and the
larger of a fixed support threshold and the order lower bound. -/
theorem ActualCoefficients.R_sharp_gap {n w z q r c₀ d A J : ℕ} {cs : List ℕ}
    (cert : ActualCoefficients n z q r 3967 3968 cs c₀ d A J)
    (cand : n ∈ Erdos1052H2Audit.candidates)
    (hs : ∀ p, p ∈ ({3967,w,z} : Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (wm : w%3=1) (zm : z%3=2) (hz : z=2^n.factorization 2+1)
    (eprime : (n.factorization 3967).Prime) :
    d=3968 ∨ (3968*max 28219 (6*n.factorization 3967+1) ≤ d ∧
      ((w≠28219 ∨ n.factorization 3967≠4703) →
        3968*max 30582 (6*n.factorization 3967+1) ≤ d)) := by
  obtain ⟨s,ds⟩ := cert.terminal_multiple
  by_cases s1 : s=1
  · exact Or.inl (by simpa only [s1,mul_one] using ds)
  obtain ⟨p,pp,ps⟩ := Nat.exists_prime_and_dvd s1
  have spos : 0<s := by
    by_contra! hn
    have zero : s=0 := by omega
    have dp := cert.terminal_pos
    rw [ds,zero,mul_zero] at dp
    omega
  have psle := Nat.le_of_dvd spos ps
  obtain ⟨ord,_,cases⟩ := cert.R_residual_prime cand hs wm zm hz eprime ds pp ps
  have plo := pp.two_le
  have ordle := Nat.le_of_dvd (by omega : 0<p-1) ord
  have bounds : 28219 ≤ s ∧ ((w≠28219 ∨ n.factorization 3967≠4703) → 30582 ≤ s) := by
    rcases cases with ⟨pw,ww,ee⟩ | ⟨_,low,_⟩
    · exact ⟨by omega, fun h => by rcases h with h|h <;> contradiction⟩
    · exact ⟨by omega, fun _ => le_trans low psle⟩
  have sep : 6*n.factorization 3967+1 ≤ s := by omega
  rw [ds]
  exact Or.inr ⟨Nat.mul_le_mul_left _ (max_le bounds.1 sep),
    fun he => Nat.mul_le_mul_left _ (max_le (bounds.2 he) sep)⟩

private theorem R_large_exponential (t : ℕ) (ht : 3≤t) :
    3968*(30582+6*t^2+1) ≤ 3967^t := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le ht
  induction k with
  | zero => decide
  | succ k ih =>
    change 3968*(30582+6*(3+k+1)^2+1) ≤ 3967^(3+k+1)
    rw [pow_succ]
    calc
      _ ≤ 3968*(30582+6*(3+k)^2+1)*3967 := by ring_nf; omega
      _ ≤ _ := Nat.mul_le_mul_right _ (ih (by omega))

/-- The terminal factor dichotomy has the same strengthened lower bound for
every admissible exponent, since the composite case has an exponential gap. -/
theorem ActualCoefficients.R_full_gap {n w z q r c₀ d A J : ℕ} {cs : List ℕ}
    (cert : ActualCoefficients n z q r 3967 3968 cs c₀ d A J)
    (cand : n ∈ Erdos1052H2Audit.candidates)
    (hs : ∀ p, p ∈ ({3967,w,z} : Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (wm : w%3=1) (zm : z%3=2) (hz : z=2^n.factorization 2+1) (qs : q ∈ simple n) :
    (d=3968 ∧ (n.factorization 3967).Prime) ∨
    (3968*max 28219 (6*n.factorization 3967+1) ≤ d ∧
      ((w≠28219 ∨ n.factorization 3967≠4703) →
        3968*max 30582 (6*n.factorization 3967+1) ≤ d)) := by
  let e := n.factorization 3967
  by_cases ep : e.Prime
  · rcases cert.R_sharp_gap cand hs wm zm hz ep with h|h
    · exact Or.inl ⟨h,ep⟩
    · exact Or.inr h
  obtain ⟨ho,large,_⟩ := mixed_R_parameters cand hs zm
  change 3<e at large
  let m := e.minFac
  let t := e/m
  have md : m∣e := Nat.minFac_dvd e
  have mp : m.Prime := Nat.minFac_prime (by omega)
  have mo : Odd m := ho.of_dvd_nat md
  have mn : m≠2 := ho.ne_two_of_dvd_nat md
  have ml : 3≤m := by have := mp.two_le; omega
  have mt : m≤t := Nat.minFac_le_div (by omega) ep
  have fac : t*m=e := Nat.div_mul_cancel md
  have et : e≤t^2 := by rw [←fac,pow_two]; exact Nat.mul_le_mul_left t mt
  have exp := R_large_exponential t (ml.trans mt)
  have rp := Nat.prime_of_mem_primeFactors (mem_simple (trace_cofactors qs cert.path).1).1
  have bound := terminal_quotient_lower (by decide : 3≤3967) (by omega : e≠0) mo ml md rp cert.terminal_eq
  change 3967^t+1 ≤ d at bound
  have all : 3968*max 30582 (6*e+1) ≤ d := by
    rcases le_total 30582 (6*e+1) with h|h
    · rw [max_eq_right h]
      omega
    · rw [max_eq_left h]
      omega
  exact Or.inr ⟨(Nat.mul_le_mul_left _ (max_le_max_right (6*e+1) (by decide : 28219≤30582))).trans all,fun _ => all⟩

/-- Possible repeated support primes in the R row, paired to the divisor
of the R exponent forced by their multiplicative order. -/
def mixedROrders : List (ℕ × ℕ) :=
  [(18439,3073),(21661,361),(24631,4105),(27259,4543),(28219,4703),
   (29671,4945),(30109,2509),(30829,2569),(39679,6613)]

private def strippedOrder (p : ℕ) := (p-1)/((p-1).gcd (186^16))

private def matchesOrder (p j : ℕ) :=
  if (3967^j+1)%p=0 then mixedROrders.any (fun pr => decide (pr.1=p ∧ pr.2∣j))
  else true

private theorem mixedRTable :
    Erdos1052MixedCandidates.survivors.all (fun p =>
      (strippedOrder p).primeFactorsList.sublists.all (fun ds => matchesOrder p ds.prod)) = true := by
  decide +kernel

/-- For arbitrary odd exponents coprime to 3 and 31, exactly nine entries in
the repeated-support list survive the R-row test, each imposing an exponent divisor. -/
theorem screened_mixed_R {p e : ℕ} (pp : p.Prime)
    (pm : p ∈ Erdos1052MixedCandidates.survivors) (he : Odd e)
    (cp : e.Coprime 186) (row : p∣3967^e+1) :
    ∃ pr ∈ mixedROrders, pr.1=p ∧ pr.2∣e := by
  let : Fact p.Prime := ⟨pp⟩
  let x : ZMod p := -(3967:ZMod p)
  have ez : ((3967^e+1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr row
  push_cast at ez
  have xe : x^e=1 := by
    dsimp [x]; rw [he.neg_pow]; linear_combination -ez
  let j := orderOf x
  have je : j∣e := orderOf_dvd_of_pow_eq_one xe
  have epos := he.pos
  have xn : x ≠ 0 := by
    intro h; rw [h,zero_pow epos.ne'] at xe; exact zero_ne_one xe
  have jp : j∣p-1 := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one xn)
  have jodd := he.of_dvd_nat je
  have jpiv : x^j=1 := pow_orderOf_eq_one x
  have jz : ((3967^j+1 : ℕ) : ZMod p)=0 := by
    dsimp [x] at jpiv
    rw [jodd.neg_pow] at jpiv
    push_cast
    linear_combination -jpiv
  have resid := Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp jz)
  let g := (p-1).gcd (186^16)
  have divides : g∣p-1 := Nat.gcd_dvd_left _ _
  have gu : strippedOrder p*g=p-1 := Nat.div_mul_cancel divides
  have cop : j.Coprime g := Nat.Coprime.of_dvd je (Nat.gcd_dvd_right _ _) (cp.pow_right 16)
  have ju : j∣strippedOrder p := cop.dvd_of_dvd_mul_right (gu ▸ jp)
  have jpos := Nat.pos_of_dvd_of_pos je epos
  have upos : strippedOrder p ≠ 0 := by
    intro h; rw [h,zero_mul] at gu; have := pp.two_le; omega
  have mem : j.primeFactorsList ∈ (strippedOrder p).primeFactorsList.sublists :=
    List.mem_sublists.mpr (Nat.primeFactorsList_sublist_of_dvd ju upos)
  have ok := List.all_eq_true.mp (List.all_eq_true.mp mixedRTable p pm) _ mem
  rw [Nat.prod_primeFactorsList jpos.ne'] at ok
  simp only [matchesOrder,resid,if_true,List.any_eq_true,decide_eq_true_eq] at ok
  obtain ⟨pr,mem,eq,dv⟩ := ok
  exact ⟨pr,mem,eq,dv.trans je⟩

#print axioms screened_mixed_R

private theorem mixedRNonWieferich :
    mixedROrders.all (fun t => decide (3967^(t.1-1) % (t.1^2) ≠ 1)) = true := by
  decide +kernel

/-- Any square power of a mixed repeated-support prime paid by the R row forces
that prime to divide the R exponent itself. -/
theorem mixed_R_square_forces_exponent {p e : ℕ} (pp : p.Prime) (p2 : p≠2)
    (pm : p ∈ Erdos1052MixedCandidates.survivors) (he : Odd e) (cp : e.Coprime 186)
    (sq : p^2∣3967^e+1) : p∣e := by
  have row := (dvd_pow_self p (by decide : 2≠0)).trans sq
  obtain ⟨pr,pmem,ppair,_⟩ := screened_mixed_R pp pm he cp row
  have nf := of_decide_eq_true (List.all_eq_true.mp mixedRNonWieferich pr pmem)
  rw [ppair] at nf
  have base : ¬p∣3967 := by
    intro dv
    exact pp.not_dvd_one ((Nat.dvd_add_right (dv.trans (dvd_pow_self _ he.pos.ne'))).mp row)
  have cq := ((pp.coprime_iff_not_dvd.mpr base).symm).pow_right 2
  let x : ZMod (p^2) := 3967
  have z : ((3967^e+1 : ℕ) : ZMod (p^2))=0 := (ZMod.natCast_eq_zero_iff _ _).mpr sq
  push_cast at z
  have xe : x^e= -1 := by dsimp [x]; linear_combination z
  have xe2 : x^(2*e)=1 := by rw [Nat.mul_comm 2 e,pow_mul,xe]; norm_num
  have ph := Nat.ModEq.pow_totient cq
  rw [Nat.totient_prime_pow pp (by decide : 0<2)] at ph
  simp only [Nat.reduceSub,pow_one] at ph
  have phi := (ZMod.natCast_eq_natCast_iff _ _ _).mpr ph
  push_cast at phi
  have jp : orderOf x∣p*(p-1) := orderOf_dvd_of_pow_eq_one phi
  by_contra pe
  have n2 : ¬p∣2 := fun d => p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp d)
  have jp2 : ¬p∣orderOf x := fun d => pe ((pp.dvd_mul.mp
    (d.trans (orderOf_dvd_of_pow_eq_one xe2))).resolve_left n2)
  have jsub : orderOf x∣p-1 := (pp.coprime_iff_not_dvd.mpr jp2).symm.dvd_of_dvd_mul_left jp
  have one : x^(p-1)=1 := orderOf_dvd_iff_pow_eq_one.mp jsub
  have one' : ((3967^(p-1) : ℕ) : ZMod (p^2))=((1 : ℕ) : ZMod (p^2)) := by
    push_cast; exact one
  have eq := (ZMod.natCast_eq_natCast_iff' _ _ _).mp one'
  have lt : 1<p^2 := by have := pp.two_le; nlinarith
  exact nf (eq.trans (Nat.mod_eq_of_lt lt))

#print axioms mixed_R_square_forces_exponent

/-- For every admissible mixed candidate, without choosing a terminal or
assuming a prime exponent, a square in the odd R cofactor forces its prime
to be w, and forces both w and the indicated order divisor to divide e. -/
theorem mixed_R_repeated_prime {n w z p : ℕ}
    (cand : n ∈ Erdos1052H2Audit.candidates)
    (hs : ∀ t, t ∈ ({3967,w,z} : Finset ℕ) ↔ t.Prime ∧ t≠2 ∧ t^2∣n)
    (zm : z%3=2) (hz : z=2^n.factorization 2+1)
    (pp : p.Prime) (sq : p^2 ∣ (3967^(n.factorization 3967)+1)/3968) :
    p=w ∧ p ∣ n.factorization 3967 ∧
      ∃ pr ∈ mixedROrders, pr.1=p ∧ pr.2∣n.factorization 3967 := by
  obtain ⟨ho,_,no31,no3,zl,wm⟩ := mixed_R_parameters cand hs zm
  obtain ⟨N,eq,hm⟩ := R_geometric_cofactor ho
  rw [eq,Nat.mul_div_cancel_left _ (by decide : 0<3968)] at sq
  have pn := (dvd_pow_self p (by decide : 2≠0)).trans sq
  have p2 : p≠2 := by
    rintro rfl
    exact ho.not_two_dvd_nat ((hm.dvd_iff (by decide : 2∣3968)).mp pn)
  have sr : p^2 ∣ 3967^(n.factorization 3967)+1 := eq ▸ dvd_mul_of_dvd_right sq _
  have pr := (dvd_pow_self p (by decide : 2≠0)).trans sr
  have perf := (candidate_data cand).1
  obtain ⟨Rp,_,Rss⟩ := (hs 3967).mp (by simp)
  have Rn : 3967 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Rp,(dvd_pow_self _ (by decide : 2≠0)).trans Rss,perf.2.ne'⟩
  have full := Finset.dvd_prod_of_mem (fun t => 1+t^n.factorization t) Rn
  rw [perf.1,Nat.add_comm 1] at full
  have cop := (Nat.coprime_two_left.mpr (pp.odd_of_ne_two p2)).symm
  have sn : p^2 ∣ n := (cop.pow_left 2).dvd_of_dvd_mul_left (sr.trans full)
  have mem := (hs p).mpr ⟨pp,p2,sn⟩
  simp only [Finset.mem_insert,Finset.mem_singleton] at mem
  have pw : p=w := by
    rcases mem with h|h|h
    · subst p
      exact (Rp.not_dvd_one ((Nat.dvd_add_right (dvd_pow_self 3967 ho.pos.ne')).mp pr)).elim
    · exact h
    · subst p
      exact (Erdos1052FermatShallow.no_odd_source (r:=3967) pp hz (by decide) zl ho
        (by simpa only [Nat.add_comm] using pr)).elim
  have cp : (n.factorization 3967).Coprime 186 :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr ho.not_two_dvd_nat).symm.mul_right
      (((show Nat.Prime 3 by decide).coprime_iff_not_dvd.mpr no3).symm.mul_right
        ((show Nat.Prime 31 by decide).coprime_iff_not_dvd.mpr no31).symm)
  exact ⟨pw,mixed_R_square_forces_exponent pp p2 (pw ▸ wm) ho cp sr,
    screened_mixed_R pp (pw ▸ wm) ho cp pr⟩

theorem mixed_R_squarefree_of_not_dvd {n w z : ℕ}
    (cand : n ∈ Erdos1052H2Audit.candidates)
    (hs : ∀ t, t ∈ ({3967,w,z} : Finset ℕ) ↔ t.Prime ∧ t≠2 ∧ t^2∣n)
    (zm : z%3=2) (hz : z=2^n.factorization 2+1) (h : ¬w∣n.factorization 3967) :
    Squarefree ((3967^(n.factorization 3967)+1)/3968) := by
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro p pp sq
  obtain ⟨rfl,dv,_⟩ := mixed_R_repeated_prime cand hs zm hz pp (by simpa only [pow_two] using sq)
  exact h dv

#print axioms mixed_R_repeated_prime
#print axioms mixed_R_squarefree_of_not_dvd

private theorem mixedProductTable : mixedROrders.all (fun pr =>
    decide (pr.1.Coprime pr.2 ∧ 7819621 ≤ pr.1*pr.2)) = true := by decide +kernel

/-- Among all nine order possibilities the smallest forced exponent multiple
in the presence of a square is 21661 * 361 = 7819621. -/
theorem mixed_R_square_exponent_multiple {n w z p : ℕ}
    (cand : n ∈ Erdos1052H2Audit.candidates)
    (hs : ∀ t, t ∈ ({3967,w,z} : Finset ℕ) ↔ t.Prime ∧ t≠2 ∧ t^2∣n)
    (zm : z%3=2) (hz : z=2^n.factorization 2+1)
    (pp : p.Prime) (sq : p^2 ∣ (3967^(n.factorization 3967)+1)/3968) :
    p=w ∧ ∃ m, (w,m) ∈ mixedROrders ∧ w*m∣n.factorization 3967 ∧ 7819621≤w*m := by
  obtain ⟨pw,we,⟨⟨v,m⟩,mem,vp,me⟩⟩ := mixed_R_repeated_prime cand hs zm hz pp sq
  change v=p at vp
  subst v
  subst w
  have good := of_decide_eq_true (List.all_eq_true.mp mixedProductTable (p,m) mem)
  exact ⟨rfl,m,mem,good.1.mul_dvd_of_dvd_of_dvd we me,good.2⟩

theorem mixed_R_squarefree_below {n w z : ℕ}
    (cand : n ∈ Erdos1052H2Audit.candidates)
    (hs : ∀ t, t ∈ ({3967,w,z} : Finset ℕ) ↔ t.Prime ∧ t≠2 ∧ t^2∣n)
    (zm : z%3=2) (hz : z=2^n.factorization 2+1) (el : n.factorization 3967 < 7819621) :
    Squarefree ((3967^(n.factorization 3967)+1)/3968) := by
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro p pp sq
  obtain ⟨_,m,_,dv,le⟩ := mixed_R_square_exponent_multiple cand hs zm hz pp
    (by simpa only [pow_two] using sq)
  exact (el.not_ge (le.trans (Nat.le_of_dvd (mixed_R_parameters cand hs zm).1.pos dv)))

#print axioms mixed_R_square_exponent_multiple
#print axioms mixed_R_squarefree_below

private theorem mixedRListedRows : mixedROrders.all
    (fun pr => decide (pr.1∣3967^pr.2+1)) = true := by decide +kernel

theorem screened_mixed_R_iff {p e : ℕ} (pp : p.Prime)
    (pm : p ∈ Erdos1052MixedCandidates.survivors) (he : Odd e) (cp : e.Coprime 186) :
    p∣3967^e+1 ↔ ∃ pr ∈ mixedROrders, pr.1=p ∧ pr.2∣e := by
  refine ⟨screened_mixed_R pp pm he cp,?_⟩
  rintro ⟨⟨v,m⟩,mem,vp,k,hk⟩
  change v=p at vp
  subst v
  change e=m*k at hk
  have ko := he.of_dvd_nat (show k∣e from hk ▸ dvd_mul_left _ _)
  have base : p∣3967^m+1 := of_decide_eq_true (List.all_eq_true.mp mixedRListedRows (p,m) mem)
  rw [hk,pow_mul]
  exact base.trans (by simpa only [one_pow] using ko.nat_add_dvd_pow_add_pow (3967^m) 1)

#print axioms screened_mixed_R_iff

private theorem mixedDenominator : mixedROrders.all
    (fun pr => decide (pr.1.Coprime 3968)) = true := by decide +kernel

/-- The nine order pairs characterize all failures of squarefreeness of the
complete R cofactor for an actual mixed candidate. -/
theorem mixed_R_squarefree_iff {n w z : ℕ}
    (cand : n ∈ Erdos1052H2Audit.candidates)
    (hs : ∀ t, t ∈ ({3967,w,z} : Finset ℕ) ↔ t.Prime ∧ t≠2 ∧ t^2∣n)
    (zm : z%3=2) (hz : z=2^n.factorization 2+1) :
    Squarefree ((3967^(n.factorization 3967)+1)/3968) ↔
      ∀ m, (w,m) ∈ mixedROrders → ¬w*m∣n.factorization 3967 := by
  constructor
  · intro sf m mem both
    have ho := (mixed_R_parameters cand hs zm).1
    obtain ⟨wp,w2,_⟩ := (hs w).mp (by simp)
    have we := (dvd_mul_right w m).trans both
    obtain ⟨k,hk⟩ := (dvd_mul_left m w).trans both
    have ko := ho.of_dvd_nat (show k∣n.factorization 3967 from hk ▸ dvd_mul_left _ _)
    have base : w∣3967^m+1 := of_decide_eq_true (List.all_eq_true.mp mixedRListedRows (w,m) mem)
    have wr : w∣3967^(n.factorization 3967)+1 := by
      rw [hk,pow_mul]
      exact base.trans (by simpa only [one_pow] using ko.nat_add_dvd_pow_add_pow (3967^m) 1)
    have srow := Erdos1052H2WTerminal.square_dvd_shift_of_dvd_exponent wp w2 we wr
    obtain ⟨N,eq,_⟩ := R_geometric_cofactor ho
    rw [eq,Nat.mul_div_cancel_left _ (by decide : 0<3968)] at sf
    rw [eq] at srow
    have cop : w.Coprime 3968 := of_decide_eq_true (List.all_eq_true.mp mixedDenominator (w,m) mem)
    have sq := (cop.pow_left 2).dvd_of_dvd_mul_left srow
    exact (Nat.squarefree_iff_prime_squarefree.mp sf w wp) (by simpa only [pow_two] using sq)
  · intro allowed
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro p pp sq
    obtain ⟨_,m,mem,dv,_⟩ := mixed_R_square_exponent_multiple cand hs zm hz pp
      (by simpa only [pow_two] using sq)
    exact allowed m mem dv

#print axioms mixed_R_squarefree_iff

#print axioms screened_R_prime
#print axioms ActualCoefficients.R_residual_prime
#print axioms ActualCoefficients.R_cyclotomic_squarefree
#print axioms ActualCoefficients.R_full_gap
#print axioms ActualCoefficients.R_sharp_gap
#print axioms ActualCoefficients.R_residual_binary_budget
end Erdos1052H2Path
