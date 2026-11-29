import H2LargeCofactor
import H2ExteriorLeaves
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand

namespace Erdos1052H2RPrimitive
set_option maxRecDepth 2400
set_option maxHeartbeats 700000
open Erdos1052H2Leaves Erdos1052H2Path Polynomial

/-- Evaluate the inclusion (X^k-1) Φ_N(X) | X^N-1 at the positive base. -/
private theorem divisor_block {k N : ℕ} (hk : k ∈ N.properDivisors) :
    (3967^k-1)*cyclotomicFactor 3967 N ∣ 3967^N-1 := by
  have poly := Polynomial.X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ hk
  have inc := map_dvd (Polynomial.evalRingHom (3967 : ℤ)) poly
  change ((X^k-1)*cyclotomic N ℤ).eval 3967 ∣ ((X:ℤ[X])^N-1).eval 3967 at inc
  simp only [eval_mul,eval_pow,eval_X,eval_sub,eval_one] at inc
  have transport (j : ℕ) : ((3967:ℤ)^j-1).natAbs = (3967:ℕ)^j-1 := by
    have pos : 1 ≤ (3967:ℕ)^j := Nat.one_le_pow _ _ (by decide)
    rw [← Int.natAbs_natCast ((3967:ℕ)^j-1), Int.natCast_sub pos]
    norm_cast
  have absinc := Int.natAbs_dvd_natAbs.mpr inc
  simpa only [Int.natAbs_mul, transport, cyclotomicFactor, Nat.cast_ofNat] using absinc

private theorem block_shift {t : ℕ} (ht : 0<t) : cyclotomicFactor 3967 (2*t) ∣ 3967^t+1 := by
  have inc := divisor_block (Nat.mem_properDivisors.mpr ⟨dvd_mul_left t 2,by omega⟩ :
    t ∈ (2*t).properDivisors)
  have xl : 1 < 3967^t := by exact Nat.one_lt_pow ht.ne' (by decide)
  have eq : (3967:ℕ)^(2*t)-1=(3967^t-1)*(3967^t+1) := by
    rw [Nat.mul_comm 2 t,pow_mul, Nat.sq_sub_sq (3967^t) 1]; simp [Nat.mul_comm]
  rw [eq] at inc
  exact (Nat.mul_dvd_mul_iff_left (by omega)).mp inc

private theorem root_of_dvd {p N : ℕ} (_pp : p.Prime) (pd : p ∣ cyclotomicFactor 3967 N) :
    (cyclotomic N (ZMod p)).IsRoot (3967 : ZMod p) := by
  have zd : (p:ℤ) ∣ (cyclotomic N ℤ).eval 3967 := Int.dvd_natAbs.mp (by exact_mod_cast pd)
  have zero := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr zd
  have compat := Polynomial.cyclotomic.eval_apply (3967 : ℤ) N (Int.castRingHom (ZMod p))
  simpa only [Int.coe_castRingHom, Int.cast_ofNat, zero, IsRoot.def] using compat

private theorem odd_block {t : ℕ} (ot : Odd t) (ht : 1<t) : ¬2∣cyclotomicFactor 3967 (2*t) := by
  intro bad
  have root := root_of_dvd Nat.prime_two bad
  let : NeZero ((t:ℕ):ZMod 2) := ⟨fun h => ot.not_two_dvd_nat ((ZMod.natCast_eq_zero_iff _ _).mp h)⟩
  have pr := (Polynomial.isRoot_cyclotomic_prime_pow_mul_iff_of_charP (p:=2) (k:=1) (m:=t)
      (R:=ZMod 2) (μ:=3967)).mp (by simpa only [pow_one] using root)
  have eq := pr.eq_orderOf
  rw [show (3967:ZMod 2)=1 by decide, orderOf_one] at eq
  omega

/-- A ramified odd prime divides this cyclotomic block at most once. -/
theorem ramified_multiplicity {p N : ℕ} (pp : p.Prime) (p2 : p≠2) (np : 0<N)
    (pn : p ∣ N) (pc : p ∣ cyclotomicFactor 3967 N) :
    (cyclotomicFactor 3967 N).factorization p ≤ 1 := by
  let : Fact p.Prime := ⟨pp⟩
  obtain ⟨k,hk⟩ := pn
  have kp : 0<k := Nat.pos_of_dvd_of_pos (hk ▸ dvd_mul_left k p) np
  have pk : N=k*p := by rw [hk,Nat.mul_comm]
  have kl : k<N := pk ▸ lt_mul_of_one_lt_right kp pp.one_lt
  have inc := divisor_block (Nat.mem_properDivisors.mpr ⟨pk ▸ dvd_mul_right k p,kl⟩)
  let x := (3967:ℕ)^k
  have xl : 1<x := Nat.one_lt_pow kp.ne' (by decide)
  have xn : 1<x^p := Nat.one_lt_pow pp.ne_zero xl
  have eqpow : (3967:ℕ)^N=(3967^k)^p := by rw [pk,pow_mul]
  rw [eqpow] at inc
  change (x-1)*cyclotomicFactor 3967 N ∣ x^p-1 at inc
  have pr : p∣x^p-1 := pc.trans ((dvd_mul_left _ _).trans inc)
  have ez := (ZMod.natCast_eq_natCast_iff 1 (x^p) p).mpr ((Nat.modEq_iff_dvd' xn.le).mpr pr)
  push_cast at ez
  rw [ZMod.pow_card] at ez
  have px : p∣x-1 := (Nat.modEq_iff_dvd' xl.le).mp
    ((ZMod.natCast_eq_natCast_iff 1 x p).mp (by exact_mod_cast ez))
  have cop : ¬p∣x := by
    intro dx
    have one : p∣x-(x-1) := Nat.dvd_sub dx px
    exact pp.not_dvd_one (by simpa only [show x-(x-1)=1 by omega] using one)
  have lift := padicValNat.pow_sub_pow (x:=x) (y:=1) (pp.odd_of_ne_two p2)
    xl px cop pp.ne_zero
  simp only [one_pow,padicValNat.self pp.one_lt] at lift
  have cn : cyclotomicFactor 3967 N ≠ 0 := by
    intro z
    rw [z,mul_zero,zero_dvd_iff] at inc
    omega
  have ex := (Nat.factorization_le_iff_dvd (mul_ne_zero (by omega) cn) (by omega)).mpr inc p
  rw [Nat.factorization_mul (by omega) cn, Finsupp.add_apply] at ex
  simp only [Nat.factorization_def _ pp] at ex ⊢
  omega

private theorem size {t : ℕ} (ht : 1<t) (ot : Odd t) :
    44089*(2*t) < cyclotomicFactor 3967 (2*t) := by
  have tt : 2<t := by
    obtain ⟨j,hh⟩ := ot
    omega
  have fpos := (Nat.totient_pos.mpr (by omega : 0<t))
  have fk : 2 ≤ t.totient := by
    have h := Nat.totient_even tt
    obtain ⟨j,ej⟩ := h
    omega
  have xl := Nat.one_lt_pow fpos.ne' (by decide : 1<2)
  have eu := Nat.ModEq.pow_totient (Nat.coprime_two_left.mpr ot)
  have tl := Nat.le_of_dvd (by omega : 0<2^t.totient-1) ((Nat.modEq_iff_dvd' xl.le).mp eu.symm)
  have big := Polynomial.sub_one_pow_totient_lt_natAbs_cyclotomic_eval (q:=3967) (n:=2*t)
    (by omega) (by decide)
  rw [Nat.totient_two_mul_of_odd ot] at big
  change 3966^t.totient < cyclotomicFactor 3967 (2*t) at big
  have scale := Nat.pow_le_pow_right (by decide : 0<1983) fk
  have powSplit : 3966^t.totient=2^t.totient*1983^t.totient := by rw [←mul_pow]; norm_num
  rw [powSplit] at big
  have h := Nat.mul_le_mul_left (2^t.totient) scale
  change 2^t.totient * 3932289 ≤ 2^t.totient * 1983^t.totient at h
  exact lt_of_le_of_lt (by omega) (lt_of_le_of_lt h big)

/-- Every nontrivial odd index coprime to 186 admits a primitive divisor
outside the particular eligible repeated base w. -/
theorem primitive_outside_w {t w : ℕ} (ht : 1<t) (ot : Odd t) (ct : t.Coprime 186)
    (wp : w.Prime) (wm : w ∈ Erdos1052MixedCandidates.survivors) :
    ∃ p : ℕ, p.Prime ∧ p ≠ w ∧ p ∣ 3967^t+1 ∧ orderOf (3967:ZMod p)=2*t ∧ 2*t∣p-1 := by
  let C := cyclotomicFactor 3967 (2*t)
  have bound := size ht ot
  change 44089*(2*t)<C at bound
  have cn : C ≠ 0 := by omega
  have htab : Erdos1052MixedCandidates.survivors.all (fun p => decide (p ≤ 44089)) = true := by decide +kernel
  have wle := of_decide_eq_true (List.all_eq_true.mp htab w wm)
  have wpPos := wp.pos
  have tp : 0<t := by omega
  have dwpos : 0<w*(2*t) := by positivity
  have key : ∃ p : ℕ, p.Prime ∧ p∣C ∧ ¬p∣2*t ∧ p≠w := by
    by_contra! no
    have inc : C ∣ w*(2*t) := by
      apply (Nat.factorization_le_iff_dvd cn dwpos.ne').mp
      intro p
      by_cases pp : p.Prime
      · by_cases pd : p∣C
        · have p2 : p ≠ 2 := fun e => odd_block ot ht (show 2∣C by rwa [←e])
          by_cases pn : p ∣ 2*t
          · have cost := ramified_multiplicity pp p2 (by omega : 0<2*t) pn pd
            exact cost.trans (pp.factorization_pos_of_dvd dwpos.ne' (pn.trans (dvd_mul_left _ _)))
          · have eq := no p pp pd pn
            subst p
            have nw := fun (bad : w^2∣C) =>
              pn ((mixed_R_square_forces_exponent wp p2 wm ot ct
                (bad.trans (block_shift (by omega)))).trans (dvd_mul_left t 2))
            have one := (wp.pow_dvd_iff_le_factorization cn (k:=2)).not.mp nw
            have term := wp.factorization_pos_of_dvd dwpos.ne' (dvd_mul_right _ _)
            omega
        · simp [Nat.factorization_eq_zero_of_not_dvd pd]
      · simp [Nat.factorization_eq_zero_of_not_prime _ pp]
    have lo := Nat.le_of_dvd dwpos inc
    have cap := Nat.mul_le_mul_right (2*t) wle
    omega
  obtain ⟨p,pp,pd,pn,pw⟩ := key
  let : Fact p.Prime := ⟨pp⟩
  let : NeZero ((2*t:ℕ):ZMod p) := ⟨fun e => pn ((ZMod.natCast_eq_zero_iff _ _).mp e)⟩
  have pr := isRoot_cyclotomic_iff.mp (root_of_dvd pp pd)
  have row := pd.trans (block_shift (by omega))
  have xn : (3967:ZMod p) ≠ 0 := by
    intro z
    have base := (ZMod.natCast_eq_zero_iff 3967 p).mp (by simpa using z)
    have q := base.trans (dvd_pow_self 3967 (by omega : t≠0))
    exact pp.not_dvd_one ((Nat.dvd_add_right q).mp row)
  exact ⟨p,pp,pw,row,pr.eq_orderOf.symm,pr.eq_orderOf ▸ ZMod.orderOf_dvd_card_sub_one xn⟩


open Erdos1052H2Supply Erdos1052H2Supply.Support Erdos1052H2SeedForest Erdos1052H2Sieve

private def strip (p : ℕ) := (p-1)/((p-1).gcd (186^16))

private theorem small_table : ∀ p ∈ smallSimple, p ≠ 31 →
    Odd (strip p) ∧ ¬ p ∣ 3967^(strip p)+1 := by decide +kernel

private theorem avoids_small {p t : ℕ} (ht : 1<t) (ct : t.Coprime 186)
    (row : p ∣ 3967^t+1) (ord : orderOf (3967:ZMod p)=2*t) (div : 2*t∣p-1) :
    p ∉ smallSimple := by
  intro s
  have p31 : p≠31 := by
    rintro rfl
    have h := orderOf_dvd_of_pow_eq_one (by decide : (3967:ZMod 31)^2=1)
    rw [ord] at h
    have := Nat.le_of_dvd (by decide : 0<2) h
    omega
  let g := (p-1).gcd (186^16)
  have cut : strip p*g=p-1 := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have tc := Nat.Coprime.of_dvd (dvd_refl t) (Nat.gcd_dvd_right (p-1) (186^16)) (ct.pow_right 16)
  have kt : t ∣ strip p := tc.dvd_of_dvd_mul_right (show t∣strip p*g by rw [cut]; exact (dvd_mul_left t 2).trans div)
  obtain ⟨k,eq⟩ := kt
  obtain ⟨os,notrow⟩ := small_table p s p31
  have ok := os.of_dvd_nat (show k ∣ strip p from eq ▸ dvd_mul_left k t)
  apply notrow
  rw [eq,pow_mul]
  exact row.trans (by simpa only [one_pow] using ok.nat_add_dvd_pow_add_pow (3967^t) 1)

/-- All nontrivial divisors of the candidate exponent force distinct simple primes
in the R row of order 2t; the concrete sieve removes all labels below 30582. -/
theorem candidate_R_primitive_family {n w z : ℕ} (cand : n ∈ Erdos1052H2Audit.candidates)
    (hs : ∀ p, p ∈ ({3967,w,z}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (zm : z%3=2) (hz : z=2^n.factorization 2+1) :
    ∃ π : ℕ → ℕ, Set.InjOn π (↑((n.factorization 3967).divisors.erase 1) : Set ℕ) ∧
    ∀ t ∈ (n.factorization 3967).divisors.erase 1,
      π t ∈ simple n ∧ 30582 ≤ π t ∧ π t ∣ 3967^n.factorization 3967+1 ∧
      orderOf (3967:ZMod (π t))=2*t ∧ 6*t∣π t-1 := by
  classical
  let e := n.factorization 3967
  obtain ⟨oe,el,no31,no3,zl,wm⟩ := mixed_R_parameters cand hs zm
  obtain ⟨wp,_,_⟩ := (hs w).mp (by simp)
  obtain ⟨zp,_,_⟩ := (hs z).mp (by simp)
  obtain ⟨rp,_,rsq⟩ := (hs 3967).mp (by simp)
  obtain ⟨perf,sevenS,_⟩ := candidate_data cand
  have rn := Nat.mem_primeFactors.mpr ⟨rp,(dvd_pow_self 3967 (by decide : 2≠0)).trans rsq,perf.2.ne'⟩
  have full := Finset.dvd_prod_of_mem (fun x => 1+x^n.factorization x) rn
  rw [perf.1,Nat.add_comm 1] at full
  have ce : e.Coprime 186 :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr oe.not_two_dvd_nat).symm.mul_right
    (((show Nat.Prime 3 by decide).coprime_iff_not_dvd.mpr no3).symm.mul_right
      ((show Nat.Prime 31 by decide).coprime_iff_not_dvd.mpr no31).symm)
  let inds := e.divisors.erase 1
  have existsP (t : ℕ) (h : t∈inds) : ∃ p, p∈simple n ∧ 30582≤p ∧ p∣3967^e+1 ∧
      orderOf (3967:ZMod p)=2*t ∧ 6*t∣p-1 := by
    obtain ⟨nt,hm⟩ := Finset.mem_erase.mp h
    have dt := Nat.dvd_of_mem_divisors hm
    have ht : 1<t := by have := Nat.pos_of_mem_divisors hm; omega
    have cot := Nat.Coprime.of_dvd_left dt ce
    obtain ⟨p,pp,pw,row,ord,div⟩ := primitive_outside_w ht (oe.of_dvd_nat dt) cot wp wm
    have pbig := Nat.le_of_dvd (by have := pp.two_le; omega : 0<p-1) div
    have p2 : p≠2 := by omega
    obtain ⟨k,hk⟩ := dt
    have ko := oe.of_dvd_nat (show k∣e from hk ▸ dvd_mul_left k t)
    have lift : p∣3967^e+1 := by
      rw [hk,pow_mul]
      exact row.trans (by simpa only [one_pow] using ko.nat_add_dvd_pow_add_pow (3967^t) 1)
    have pn := (Nat.coprime_two_left.mpr (pp.odd_of_ne_two p2)).symm.dvd_of_dvd_mul_left (lift.trans full)
    have pR : p≠3967 := by
      rintro rfl
      exact rp.not_dvd_one ((Nat.dvd_add_right (dvd_pow_self 3967 oe.pos.ne')).mp lift)
    have pz : p≠z := by
      rintro rfl
      exact Erdos1052FermatShallow.no_odd_source (r:=3967) zp hz (by decide) zl oe
        (by simpa only [Nat.add_comm] using lift)
    have ps := simple_of_dvd perf.2.ne' hs pp p2 pn (by simp [pw,pz,pR])
    have hi : 30582≤p := by
      by_contra! lo
      exact avoids_small ht cot row ord div (simple_below cand p ps lo)
    have mod3 := simple_mod_three perf sevenS ps (by omega) (by omega)
    have cop : Nat.Coprime 3 (2*t) := (show Nat.Prime 3 by decide).coprime_iff_not_dvd.mpr
      (fun h => no3 (((show Nat.Prime 3 by decide).dvd_mul.mp h).resolve_left (by decide) |>.trans
        (Nat.dvd_of_mem_divisors hm)))
    exact ⟨p,ps,hi,lift,ord,by simpa only [←Nat.mul_assoc] using
      cop.mul_dvd_of_dvd_of_dvd (by omega : 3∣p-1) div⟩
  choose! π sp using existsP
  refine ⟨π,?_,sp⟩
  intro i hi j hj eq
  have oi := (sp i hi).2.2.2.1
  have oj := (sp j hj).2.2.2.1
  rw [eq,oj] at oi
  omega


/-- At most one primitive prime is consumed by the selected terminal r. All the
others divide the genuine quotient d/3968 and enter the side forest as roots. -/
theorem R_side_primes {n w z q r c₀ d A J : ℕ} {cs : List ℕ}
    (cert : ActualCoefficients n z q r 3967 3968 cs c₀ d A J)
    (cand : n ∈ Erdos1052H2Audit.candidates)
    (hs : ∀ p, p ∈ ({3967,w,z}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (zm : z%3=2) (hz : z=2^n.factorization 2+1) (qs : q∈simple n) :
    (n.factorization 3967).divisors.card ≤ (sideForest n A).card + 2 ∧
    3968 * (∏ t ∈ ((n.factorization 3967).divisors.erase 1).erase (n.factorization 3967),
      max 30582 (6*t+1)) ≤ d := by
  classical
  let e := n.factorization 3967
  let D := e.divisors.erase 1
  obtain ⟨_,large,_⟩ := mixed_R_parameters cand hs zm
  change 3<e at large
  have one := Nat.one_mem_divisors.mpr (by omega : e ≠ 0)
  have em : e∈D := Finset.mem_erase.mpr ⟨by omega,Nat.mem_divisors_self e (by omega)⟩
  obtain ⟨π,inj,spec⟩ := candidate_R_primitive_family cand hs zm hz
  change Set.InjOn π (↑D : Set ℕ) at inj
  obtain ⟨u,um,excluded⟩ : ∃ u∈D, ∀ t∈D.erase u, π t≠r := by
    by_cases hit : ∃ u∈D, π u=r
    · obtain ⟨u,um,eq⟩ := hit
      exact ⟨u,um,fun t hm h => (Finset.mem_erase.mp hm).1
        (inj (Finset.mem_of_mem_erase hm) um (h.trans eq.symm))⟩
    · exact ⟨e,em,fun t hm h => hit ⟨t,Finset.mem_of_mem_erase hm,h⟩⟩
  let T := D.erase u
  let s := d/3968
  have sd : s*3968=d := Nat.div_mul_cancel cert.terminal_multiple
  have sp : s≠0 := by intro sn; rw [sn,zero_mul] at sd; have := cert.terminal_pos; omega
  have rp := Nat.prime_of_mem_primeFactors (mem_simple (trace_cofactors qs cert.path).1).1
  have usePrime {t : ℕ} (h : t∈T) : π t∈sideForest n A ∧ π t∈s.primeFactors := by
    obtain ⟨ps,hi,row,_,_⟩ := spec t (Finset.mem_of_mem_erase h)
    have pp := Nat.prime_of_mem_primeFactors (mem_simple ps).1
    rw [cert.terminal_eq] at row
    have pd := (pp.dvd_mul.mp row).resolve_right (fun pr => excluded _ h ((Nat.prime_dvd_prime_iff_eq pp rp).mp pr))
    have pa : π t ∣ A := cert.product ▸ dvd_mul_of_dvd_left pd (prodCoeff c₀ cs)
    have sdv : π t∣s := (pp.dvd_mul.mp (show π t∣s*3968 by rw [sd]; exact pd)).resolve_right
      (fun tiny => (by omega : ¬π t≤3968) (Nat.le_of_dvd (by decide : 0<3968) tiny))
    have not7 : π t ∉ seven := by
      intro mem
      simp only [seven,Finset.mem_insert,Finset.mem_singleton] at mem
      omega
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨ps,not7⟩, π t,ps,pa,Relation.ReflTransGen.refl⟩,
      Nat.mem_primeFactors.mpr ⟨pp,sdv,sp⟩⟩
  have im : Set.InjOn π (↑T : Set ℕ) := fun _ h _ j eq =>
    inj (Finset.mem_of_mem_erase h) (Finset.mem_of_mem_erase j) eq
  have count := Finset.card_le_card_of_injOn (s:=T) (t:=sideForest n A) π (fun _ h => (usePrime h).1) im
  have cd : D.card+1=e.divisors.card := Finset.card_erase_add_one one
  have ct : T.card+1=D.card := Finset.card_erase_add_one um
  refine ⟨by change e.divisors.card ≤ _; omega,?_⟩
  have sub : T.image π ⊆ s.primeFactors := by
    intro p h
    obtain ⟨t,hm,rfl⟩ := Finset.mem_image.mp h
    exact (usePrime hm).2
  have prodD := (Finset.prod_dvd_prod_of_subset _ _ id sub).trans (Nat.prod_primeFactors_dvd s)
  rw [Finset.prod_image im] at prodD
  let F := fun t : ℕ => max 30582 (6*t+1)
  have bound : ∏ t∈T,F t ≤ s := by
    refine le_trans (Finset.prod_le_prod' ?_) (Nat.le_of_dvd (Nat.pos_of_ne_zero sp) prodD)
    intro t h
    obtain ⟨ps,hi,_,_,dv⟩ := spec t (Finset.mem_of_mem_erase h)
    have pl := Nat.le_of_dvd (by omega : 0<π t-1) dv
    exact max_le hi (by simpa only [id_eq] using (by omega : 6*t+1≤π t))
  have eMax := Nat.le_of_dvd (by omega : 0<e) (Nat.dvd_of_mem_divisors (Finset.mem_of_mem_erase um))
  have fm : F u ≤ F e := max_le_max_left _ (by omega)
  have monot := Nat.mul_le_mul_right (∏ t ∈ T,F t) fm
  change F u * (∏ t∈D.erase u, F t) ≤ F e * (∏ t∈T, F t) at monot
  rw [Finset.mul_prod_erase D F um, ← Finset.mul_prod_erase D F em] at monot
  have endBound := (Nat.le_of_mul_le_mul_left monot (by dsimp [F]; omega)).trans bound
  rw [←sd,Nat.mul_comm s]
  exact Nat.mul_le_mul_left 3968 endBound

/-- The forced primes consume a binary unit each besides the selected terminal. -/
theorem shallow_R_divisor_budget {n w z q r c₀ d A J : ℕ} {cs : List ℕ}
    (cert : ActualCoefficients n z q r 3967 3968 cs c₀ d A J)
    (cand : n ∈ Erdos1052H2Audit.candidates)
    (hs : ∀ p, p ∈ ({3967,w,z}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (wm : w%3=1) (zm : z%3=2) (hz : z=2^n.factorization 2+1)
    (H : ∑ x ∈ n.primeFactors \ inside n z, shiftWeight n z x = 2)
    (qs : q∈simple n) (qo : q ∉ inside n z) (sh : ∀ p∈inside n z, (p+1).factorization z ≤ 2) :
    2*A.factorization 2 + 2*(n.factorization 3967).divisors.card + 38 ≤ n.factorization 2 := by
  classical
  have budget := cert.candidate_shallow_joint_forest_budget cand hs wm zm hz H qs qo (Or.inl ⟨rfl,rfl⟩) sh
  have count := (R_side_primes cert cand hs zm hz qs).1
  have cost : (sideForest n A).card ≤ ∑ p∈sideForest n A,(p+1).factorization 2 := by
    rw [Finset.card_eq_sum_ones]
    apply Finset.sum_le_sum
    intro p hp
    have ps := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1).1
    exact Nat.prime_two.factorization_pos_of_dvd (by omega) (Erdos1052SeedFactors.simple_shift_even ps)
  omega

end Erdos1052H2RPrimitive
#print axioms Erdos1052H2RPrimitive.ramified_multiplicity
#print axioms Erdos1052H2RPrimitive.primitive_outside_w

#print axioms Erdos1052H2RPrimitive.candidate_R_primitive_family

#print axioms Erdos1052H2RPrimitive.R_side_primes
#print axioms Erdos1052H2RPrimitive.shallow_R_divisor_budget
