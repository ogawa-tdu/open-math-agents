import FermatPrimeSeedGrowth

/-! Counts of single and double seed suppliers at a prime binary shift. -/
namespace Erdos1052FermatShallow
open Erdos1052H2Supply Erdos1052H2Supply.Support Erdos1052H2PairModThree
set_option maxHeartbeats 3000000

def donors (n z k : ℕ) : Finset ℕ :=
  (simple n \ seven).filter (fun q => (1+q).factorization z=k)

/-- An odd exponent cannot make a small base equal minus one at a Fermat prime. -/
theorem no_odd_source {z a r e : ℕ} (zp : z.Prime) (hz : z=2^a+1)
    (lo : 0<r) (hi : 1+r<z) (he : Odd e) : ¬z∣1+r^e := by
  let : Fact z.Prime := ⟨zp⟩
  intro hd
  have v := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at v
  have neg : (r : ZMod z)^e = -1 := eq_neg_of_add_eq_zero_right v
  have nz : (r : ZMod z)≠0 := fun eq =>
    (by omega : ¬z≤r) (Nat.le_of_dvd lo ((ZMod.natCast_eq_zero_iff _ _).mp eq))
  let u : ZMod z := -(r:ZMod z)
  have first : orderOf u ∣ e := orderOf_dvd_iff_pow_eq_one.mpr (by
    dsimp [u]; rw [he.neg_pow,neg,neg_neg])
  have second : orderOf u ∣ 2^a := by
    have eq : z-1=2^a := by omega
    rw [←eq,orderOf_dvd_iff_pow_eq_one]
    exact ZMod.pow_card_sub_one_eq_one (neg_ne_zero.mpr nz)
  have co := (Nat.coprime_two_right.mpr he).pow_right a
  have one : orderOf u=1 := Nat.dvd_one.mp (co.gcd_eq_one ▸ Nat.dvd_gcd first second)
  have ux := orderOf_eq_one_iff.mp one
  have zero : (1:ZMod z)+(r:ZMod z)=0 := by dsimp [u] at ux; linear_combination -ux
  have dv : z∣1+r := (ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; exact zero)
  exact hi.not_ge (Nat.le_of_dvd (by omega) dv)

private theorem simple_cost {n q : ℕ} (hq : q∈simple n) : 1≤(1+q).factorization 2 := by
  obtain ⟨hm,h2,_⟩ := mem_simple hq
  have odd := (Nat.prime_of_mem_primeFactors hm).odd_of_ne_two h2
  exact Nat.prime_two.factorization_pos_of_dvd (by omega)
    (even_iff_two_dvd.mp (Odd.add_odd (by decide : Odd 1) odd))

theorem single_cost {n w z q : ℕ} (perf : ByUnitaryProduct n)
    (hS : ∀ p, p∈({3967,w,z}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (wm : w%3=1) (zm : z%3=2) (sevenIn : seven ⊆ simple n)
    (hq : q∈simple n \ seven) (single : (1+q).factorization z=1) :
    2≤(1+q).factorization 2 := by
  obtain ⟨qs,out⟩ := Finset.mem_sdiff.mp hq
  have q3 := simple_mod_three perf sevenIn qs (fun e => out (e ▸ (by decide : 3∈seven)))
    (fun e => out (e ▸ (by decide : 5∈seven)))
  obtain ⟨zp,z2,_⟩ := (hS z).mp (by simp)
  have zd : z∣1+q := by
    simpa using (zp.pow_dvd_iff_le_factorization (by omega : 1+q≠0)).mpr
      (show 1≤(1+q).factorization z by omega)
  have zd2 : 2∣1+q := by
    simpa using (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : 1+q≠0)).mpr (simple_cost qs)
  have co := Nat.coprime_two_left.mpr (zp.odd_of_ne_two z2)
  obtain ⟨m,split⟩ := co.mul_dvd_of_dvd_of_dvd zd2 zd
  have mm : m%3=2 := by
    have h : ((2*(z%3))%3*(m%3))%3=(1+q)%3 := by
      conv_rhs => rw [split]
      simp [Nat.mul_mod]
    rw [zm] at h
    omega
  obtain ⟨p,pp,d,pm⟩ := witness_prime mm
  have pq : p∣1+q := d.trans (split ▸ dvd_mul_left m _)
  have five : p≠5 := by
    intro hh; subst p
    have eq := source_unique perf (sevenIn (by decide : 5∈seven)) qs
      (sevenIn (by decide : 19∈seven)) (by simpa [Nat.add_comm] using pq) (by decide)
    exact out (eq ▸ (by decide : 19∈seven))
  by_cases h2 : p=2
  · subst p
    have dv : 2^2∣1+q := by
      obtain ⟨k,kk⟩ := d
      exact ⟨z*k, by rw [split,kk]; ring⟩
    exact (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp dv
  have term := Finset.dvd_prod_of_mem (fun b=>1+b^n.factorization b) (mem_simple qs).1
  rw [perf.1,(mem_simple qs).2.2,pow_one] at term
  have pn := (pp.dvd_mul.mp (pq.trans term)).resolve_left
    (fun hd => h2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp hd))
  have pz := only_seed perf hS rfl wm sevenIn pp pn h2 five pm
  subst p
  have dv : z^2∣1+q := by
    obtain ⟨k,kk⟩ := d
    exact ⟨2*k, by rw [split,kk]; ring⟩
  have := (zp.pow_dvd_iff_le_factorization (by omega : 1+q≠0)).mp dv
  omega

theorem simple_budget {n w z : ℕ} (perf : ByUnitaryProduct n)
    (hS : ∀ p, p∈({3967,w,z}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (hs : seven ⊆ simple n) (ho : Odd (n.factorization 3967))
    (wl : 3967<w) (zl : w<z) :
    31 + (∑ q ∈ simple n \ seven,(1+q).factorization 2) ≤ n.factorization 2 := by
  let R : Finset ℕ := {3967,w,z}
  let B := fun q => (1+q^n.factorization q).factorization 2
  have rep {p : ℕ} (mem : p∈R) : p∈n.primeFactors ∧ 2≤n.factorization p := by
    obtain ⟨hp,_,hd⟩ := (hS p).mp mem
    exact ⟨Nat.mem_primeFactors.mpr ⟨hp,(dvd_pow_self p (by decide : 2≠0)).trans hd,perf.2.ne'⟩,
      (hp.pow_dvd_iff_le_factorization perf.2.ne').mp hd⟩
  have sub : R ∪ simple n ⊆ n.primeFactors := by
    intro p m
    rcases Finset.mem_union.mp m with h|h
    · exact (rep h).1
    · exact (mem_simple h).1
  have dis : Disjoint R (simple n) := Finset.disjoint_left.mpr (by
    intro p m s
    have g := (rep m).2
    have v := (mem_simple s).2.2
    clear * - g v
    omega)
  have total := congrArg (fun d : ℕ => d.factorization 2) perf.1
  change (∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q)).factorization 2 = _ at total
  rw [Nat.factorization_prod (fun q _ => by omega),Finsupp.finsetSum_apply,
    Nat.factorization_mul (by decide) perf.2.ne',Finsupp.add_apply,
    Nat.prime_two.factorization_self] at total
  change (∑ q ∈ n.primeFactors,B q) = _ at total
  have portion : (∑ q ∈ R,B q)+(∑ q ∈ simple n,B q) ≤ 1 + n.factorization 2 := by
    rw [←Finset.sum_union dis,←total]
    exact Finset.sum_le_sum_of_subset sub
  have sim : (∑ q ∈ simple n,B q) = ∑ q ∈ simple n,(1+q).factorization 2 := by
    apply Finset.sum_congr rfl
    intro q hq
    simp [B,(mem_simple hq).2.2]
  have r7 : 7 ≤ B 3967 := by
    apply (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.add_pos_left (by decide : 0<1) _).ne').mp
    change 128∣1+3967^n.factorization 3967
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    rw [show (3967 : ZMod 128) = -1 by decide,ho.neg_one_pow,add_neg_cancel]
  have one (p : ℕ) (po : Odd p) : 1 ≤ B p := by
    apply Nat.prime_two.factorization_pos_of_dvd (Nat.add_pos_left (by decide : 0<1) _).ne'
    exact even_iff_two_dvd.mp (Odd.add_odd (by decide : Odd 1) (po.pow))
  obtain ⟨wp,w2,_⟩ := (hS w).mp (by simp)
  obtain ⟨zp,z2,_⟩ := (hS z).mp (by simp)
  have wb := one w (wp.odd_of_ne_two w2)
  have zb := one z (zp.odd_of_ne_two z2)
  have nums : (∑ q ∈ R,B q) = B 3967 + (B w + B z) := by
    simp [R,show (3967:ℕ)≠w by omega,show (3967:ℕ)≠z by omega,show w≠z by omega]
  have sm := Finset.sum_sdiff (f:=fun q => (1+q).factorization 2) hs
  have atTwo (k v : ℕ) (kp : 0<k) (d : 2^v∣k) (d' : ¬2^(v+1)∣k) : k.factorization 2=v := by
    have lo := (Nat.prime_two.pow_dvd_iff_le_factorization kp.ne').mp d
    have hi : ¬v+1 ≤ k.factorization 2 := fun h => d' ((Nat.prime_two.pow_dvd_iff_le_factorization kp.ne').mpr h)
    clear * - lo hi
    omega
  have st : (∑ q ∈ seven,(1+q).factorization 2) = 23 := by
    norm_num [seven,Finset.sum_insert]
    rw [atTwo 4 2 (by decide) (by decide) (by decide),
      atTwo 6 1 (by decide) (by decide) (by decide),
      atTwo 8 3 (by decide) (by decide) (by decide),
      atTwo 20 2 (by decide) (by decide) (by decide),
      atTwo 32 5 (by decide) (by decide) (by decide),
      atTwo 224 5 (by decide) (by decide) (by decide),
      atTwo 608 5 (by decide) (by decide) (by decide)]
    decide
  rw [st] at sm
  change (∑ q ∈ simple n \ seven,(1+q).factorization 2) + 23 = _ at sm
  rw [nums,sim] at portion
  clear * - portion r7 wb zb sm
  omega

theorem binary_cost {n w z : ℕ} (perf : ByUnitaryProduct n)
    (hS : ∀ p, p∈({3967,w,z}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (hs : seven ⊆ simple n) (ho : Odd (n.factorization 3967))
    (wl : 3967<w) (zl : w<z) (wm : w%3=1) (zm : z%3=2) :
    2*(donors n z 1).card+(donors n z 2).card+31 ≤ n.factorization 2 := by
  have u := simple_budget perf hS hs ho wl zl
  have cost : 2*(donors n z 1).card+(donors n z 2).card ≤
      ∑ q∈simple n \ seven,(1+q).factorization 2 := by
    simp only [donors,Finset.card_filter,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro q hq
    by_cases s : (1+q).factorization z=1
    · simpa [s] using (single_cost perf hS wm zm hs hq s)
    by_cases d : (1+q).factorization z=2
    · simpa [s,d] using simple_cost (Finset.mem_sdiff.mp hq).1
    · simp [s,d]
  omega

theorem balance {n w z : ℕ} (perf : ByUnitaryProduct n)
    (hS : ∀ p, p∈({3967,w,z}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (hR : Odd (n.factorization 3967)) (zlo : 3968<z)
    (hz : z=2^(n.factorization 2)+1) (wz : ¬z∣1+w^n.factorization w) :
    n.factorization z=1+∑ q∈simple n,(1+q).factorization z := by
  have hn := perf.2.ne'
  obtain ⟨zp,_,zsq⟩ := (hS z).mp (by simp)
  have htwo : 2∈n.primeFactors := by
    apply Nat.mem_primeFactors.mpr; refine ⟨Nat.prime_two,?_,hn⟩
    by_contra hd
    rw [Nat.factorization_eq_zero_of_not_dvd hd] at hz
    omega
  have zexp := (zp.pow_dvd_iff_le_factorization hn).mp zsq
  have zd := dvd_pow_self z (show n.factorization z≠0 by omega)
  have zz : ¬z∣1+z^(n.factorization z) := by
    intro h
    exact (by omega : ¬z≤1) (Nat.le_of_dvd (by decide : 0<1) ((Nat.dvd_add_iff_left zd).mpr h))
  have rz := no_odd_source (r:=3967) zp hz (by decide) zlo hR
  let B := fun q => (1+q^n.factorization q).factorization z
  have full := congrArg (fun d : ℕ => d.factorization z) perf.1
  change (∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q)).factorization z = _ at full
  rw [Nat.factorization_prod (fun q _ => by omega),Finsupp.finsetSum_apply,
    Nat.factorization_mul (by decide) hn,Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (fun d => (by omega : ¬z≤2) (Nat.le_of_dvd (by decide) d)),zero_add] at full
  change (∑ q ∈ n.primeFactors,B q) = _ at full
  have b2 : B 2=1 := by
    change (1+2^n.factorization 2).factorization z=1
    rw [Nat.add_comm,←hz,zp.factorization_self]
  rw [←full,show simple n = n.primeFactors.filter (fun q => q≠2 ∧ n.factorization q=1) from rfl,Finset.sum_filter]
  calc
    _ = ∑ q ∈ n.primeFactors,
        ((if q=2 then B 2 else 0)+(if q≠2 ∧ n.factorization q=1 then (1+q).factorization z else 0)) := by
          apply Finset.sum_congr rfl
          intro q hq
          by_cases q2 : q=2
          · subst q; simp
          by_cases s : n.factorization q=1
          · simp [B,q2,s]
          have pp := Nat.prime_of_mem_primeFactors hq
          have pos := pp.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hq)
          have rep := (hS q).mpr ⟨pp,q2,(pp.pow_dvd_iff_le_factorization hn).mpr
            (show 2≤n.factorization q by clear * - pos s; omega)⟩
          simp only [Finset.mem_insert,Finset.mem_singleton] at rep
          simp only [s,q2,if_false,and_false,add_zero]
          apply Nat.factorization_eq_zero_of_not_dvd
          rcases rep with rfl|rfl|rfl
          · exact rz
          · exact wz
          · exact zz
    _ = _ := by rw [Finset.sum_add_distrib]; simp [htwo,b2]


/-- The shallow branch forces g=a and at least ceil((a+29)/3) double suppliers.
The divisibility hypothesis is a consequence of FermatPrimeSeedGrowth. -/
theorem shallow {n w z : ℕ} (perf : ByUnitaryProduct n)
    (hS : ∀ p, p∈({3967,w,z}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (hs : seven⊆simple n) (ho : Odd (n.factorization 3967)) (wl : 3967<w)
    (zl : w<z) (wm : w%3=1) (zm : z%3=2) (hz : z=2^(n.factorization 2)+1)
    (divides : n.factorization 2 ∣ n.factorization z)
    (wz : ¬z∣1+w^n.factorization w)
    (sh : ∀ q∈simple n, (1+q).factorization z ≤ 2) :
    n.factorization z=n.factorization 2 ∧ n.factorization 2+29 ≤ 3*(donors n z 2).card := by
  have budget := binary_cost perf hS hs ho wl zl wm zm
  have bal := balance perf hS ho (by omega) hz wz
  have small : (∑ q∈seven,(1+q).factorization z)=0 := by
    apply Finset.sum_eq_zero
    intro q hq
    have lim : q≤607 := by
      simp only [seven,Finset.mem_insert,Finset.mem_singleton] at hq
      omega
    exact Nat.factorization_eq_zero_of_not_dvd
      (fun dv => (by omega : ¬z≤1+q) (Nat.le_of_dvd (by omega) dv))
  have eq := Finset.sum_sdiff (f:=fun q => (1+q).factorization z) hs
  rw [small,add_zero] at eq
  rw [←eq] at bal
  have count : (∑ q∈simple n \ seven,(1+q).factorization z)=
      (donors n z 1).card+2*(donors n z 2).card := by
    simp only [donors,Finset.card_filter,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro q hq
    have v := sh q (Finset.mem_sdiff.mp hq).1
    rcases (show (1+q).factorization z=0 ∨ (1+q).factorization z=1 ∨ (1+q).factorization z=2
      by omega) with e|e|e <;> simp [e]
  rw [count] at bal
  have lt : n.factorization z<2*n.factorization 2 := by omega
  obtain ⟨k,hk⟩ := divides
  have k1 : k=1 := by
    by_contra ne
    rcases Nat.eq_zero_or_pos k with k0|kp
    · simp [k0] at hk; omega
    have bound := Nat.mul_le_mul_left (n.factorization 2) (show 2≤k by omega)
    omega
  rw [k1,mul_one] at hk
  exact ⟨hk,by omega⟩

/-- A double supplier consumes either one or at least three powers of two. -/
theorem double_cost {n w z q : ℕ} (perf : ByUnitaryProduct n)
    (hS : ∀ p, p∈({3967,w,z}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (wm : w%3=1) (zm : z%3=2) (sevenIn : seven ⊆ simple n)
    (hq : q∈simple n \ seven) (dbl : (1+q).factorization z=2) :
    (1+q).factorization 2 ≠ 2 := by
  intro two
  obtain ⟨qs,out⟩ := Finset.mem_sdiff.mp hq
  have q3 := simple_mod_three perf sevenIn qs (fun e => out (e ▸ (by decide : 3∈seven)))
    (fun e => out (e ▸ (by decide : 5∈seven)))
  obtain ⟨zp,z2,_⟩ := (hS z).mp (by simp)
  have zd := (zp.pow_dvd_iff_le_factorization (by omega : 1+q≠0)).mpr (le_of_eq dbl.symm)
  have q4 := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : 1+q≠0)).mpr (le_of_eq two.symm)
  have co := ((Nat.coprime_two_left.mpr (zp.odd_of_ne_two z2)).pow_left 2).pow_right 2
  obtain ⟨m,split⟩ := co.mul_dvd_of_dvd_of_dvd q4 zd
  have mm : m%3=2 := by
    have hc : (1+q)%3=((2^2*(z%3)^2)%3*(m%3))%3 := by
      rw [split]; simp [Nat.mul_mod,Nat.pow_mod]
    rw [zm] at hc
    omega
  obtain ⟨p,pp,d,pm⟩ := witness_prime mm
  have pq : p∣1+q := d.trans (split ▸ dvd_mul_left m _)
  have five : p≠5 := by
    intro hh; subst p
    have eq := source_unique perf (sevenIn (by decide : 5∈seven)) qs
      (sevenIn (by decide : 19∈seven)) (by simpa [Nat.add_comm] using pq) (by decide)
    exact out (eq ▸ (by decide : 19∈seven))
  by_cases h2 : p=2
  · subst p
    have dv : 2^3∣1+q := by
      obtain ⟨k,kk⟩ := d
      exact ⟨z^2*k, by rw [split,kk]; ring⟩
    have := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : 1+q≠0)).mp dv
    omega
  have term := Finset.dvd_prod_of_mem (fun b=>1+b^n.factorization b) (mem_simple qs).1
  rw [perf.1,(mem_simple qs).2.2,pow_one] at term
  have pn := (pp.dvd_mul.mp (pq.trans term)).resolve_left
    (fun hd => h2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp hd))
  have pz := only_seed perf hS rfl wm sevenIn pp pn h2 five pm
  subst p
  have dv : z^3∣1+q := by
    obtain ⟨k,kk⟩ := d
    exact ⟨4*k, by rw [split,kk]; ring⟩
  have := (zp.pow_dvd_iff_le_factorization (by omega : 1+q≠0)).mp dv
  omega

/-- Counting double suppliers whose shifted integer has exactly one factor two. -/
theorem cheap_double_count {n w z : ℕ} (perf : ByUnitaryProduct n)
    (hS : ∀ p, p∈({3967,w,z}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (hs : seven⊆simple n) (ho : Odd (n.factorization 3967)) (wl : 3967<w)
    (zl : w<z) (wm : w%3=1) (zm : z%3=2) (hz : z=2^(n.factorization 2)+1)
    (divides : n.factorization 2 ∣ n.factorization z)
    (wz : ¬z∣1+w^n.factorization w)
    (sh : ∀ q∈simple n, (1+q).factorization z ≤ 2) :
    n.factorization 2 + 59 ≤ 4*((simple n \ seven).filter
      (fun q => (1+q).factorization z=2 ∧ (1+q).factorization 2=1)).card := by
  have eqag := (shallow perf hS hs ho wl zl wm zm hz divides wz sh).1
  have bal := balance perf hS ho (by omega) hz wz
  have cap := simple_budget perf hS hs ho wl zl
  have small : (∑ q∈seven,(1+q).factorization z)=0 := by
    apply Finset.sum_eq_zero
    intro q hq
    have lim : q≤607 := by
      simp only [seven,Finset.mem_insert,Finset.mem_singleton] at hq
      omega
    exact Nat.factorization_eq_zero_of_not_dvd
      (fun dv => (by omega : ¬z≤1+q) (Nat.le_of_dvd (by omega) dv))
  have split := Finset.sum_sdiff (f:=fun q => (1+q).factorization z) hs
  rw [small,add_zero] at split
  rw [←split] at bal
  have inequality : 3*(∑ q∈simple n \ seven,(1+q).factorization z) ≤
      2*(∑ q∈simple n \ seven,(1+q).factorization 2) +
      4*((simple n \ seven).filter (fun q => (1+q).factorization z=2 ∧ (1+q).factorization 2=1)).card := by
    simp only [Finset.card_filter,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro q hq
    have v := sh q (Finset.mem_sdiff.mp hq).1
    by_cases d : (1+q).factorization z=2
    · have ne := double_cost perf hS wm zm hs hq d
      have low := simple_cost (Finset.mem_sdiff.mp hq).1
      by_cases u : (1+q).factorization 2=1
      · simp [d,u]
      · simp [d,u]; omega
    by_cases s : (1+q).factorization z=1
    · have lo := single_cost perf hS wm zm hs hq s
      simp [s]; omega
    · simp [show (1+q).factorization z=0 by omega]
  omega

end Erdos1052FermatShallow
#print axioms Erdos1052FermatShallow.no_odd_source
#print axioms Erdos1052FermatShallow.single_cost
#print axioms Erdos1052FermatShallow.binary_cost
#print axioms Erdos1052FermatShallow.balance
#print axioms Erdos1052FermatShallow.shallow

#print axioms Erdos1052FermatShallow.double_cost

#print axioms Erdos1052FermatShallow.cheap_double_count
