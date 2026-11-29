import H2JointForestBudget

namespace Erdos1052H2SeedNondonor
open Erdos1052H2Supply Erdos1052H2Supply.Support Erdos1052H2SeedForest

/-- Odd prime divisors of the pure dyadic component lie in one progression. -/
theorem dyadic_order {z p h : ℕ} (pr : p.Prime) (p2 : p ≠ 2)
    (row : p ∣ z^(2^h)+1) : 2^(h+1) ∣ p-1 := by
  let : Fact p.Prime := ⟨pr⟩
  have zz := (ZMod.natCast_eq_zero_iff _ _).mpr row
  push_cast at zz
  have zp : (z:ZMod p)^(2^h) = -1 := eq_neg_of_add_eq_zero_left zz
  have diff : (-1:ZMod p) ≠ 1 := by
    intro bad
    have zero : (2:ZMod p)=0 := by linear_combination -bad
    have dv := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using zero)
    exact p2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp dv)
  have whole : (z:ZMod p)^(2^(h+1))=1 := by rw [pow_succ,pow_mul,zp]; norm_num
  have ord : orderOf (z:ZMod p)=2^(h+1) := orderOf_eq_prime_pow (zp ▸ diff) whole
  have nz : (z:ZMod p)≠0 := by intro v; rw [v,zero_pow (by positivity)] at whole; exact zero_ne_one whole
  rw [←ord]
  exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nz)

private theorem signed_product {M : ℕ} (D : Finset ℕ)
    (h : ∀ p ∈ D, M ∣ p+1) :
    (∏ p ∈ D, (p:ZMod M))=1 ∨ (∏ p ∈ D, (p:ZMod M)) = -1 := by
  classical
  induction D using Finset.induction_on with
  | empty => simp
  | @insert p S hs ih =>
    have dv := h p (Finset.mem_insert_self p S)
    have zz := (ZMod.natCast_eq_zero_iff _ _).mpr dv
    push_cast at zz
    have pn : (p:ZMod M) = -1 := eq_neg_of_add_eq_zero_left zz
    have inner := ih (fun x hx => h x (Finset.mem_insert_of_mem hx))
    rw [Finset.prod_insert hs,pn]
    rcases inner with pos|neg <;> simp [*]

/-- The part of the dyadic component not supplying z has large product. -/
theorem nondonor_product {C z k : ℕ} (T : Finset ℕ)
    (row : 2*C = z^k+1) (kl : 2≤k) (zl : 3≤z)
    (split : (∏ p ∈ T, p) = C)
    (don : ∀ p ∈ T, z ∣ p+1 → z^2 ∣ p+1) :
    z^2-1 ≤ 2*(∏ p ∈ T.filter (fun p => ¬ z ∣ p+1), p) := by
  classical
  let D := T.filter (fun p => z ∣ p+1)
  let F := T.filter (fun p => ¬ z ∣ p+1)
  let U := ∏ p ∈ F, p
  let M := z^2
  have sign := signed_product (M:=M) D (fun p hp => don _ (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2)
  have eq : (∏ p ∈ D, p)*U=C := (Finset.prod_filter_mul_prod_filter_not T (fun p => z∣p+1) id).trans split
  have left : (2:ZMod M)*(∏ p ∈ D, (p:ZMod M))*(U:ZMod M)=1 := by
    have van : ((z:ZMod M)^k)=0 := by
      have d : M ∣ z^k := pow_dvd_pow z kl
      exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).mpr d
    have cast := congrArg (fun t:ℕ => (t:ZMod M)) (congrArg (fun t:ℕ => 2*t) eq)
    have cast' := congrArg (fun t:ℕ => (t:ZMod M)) row
    push_cast at cast cast'
    rw [van,zero_add] at cast'
    rw [mul_assoc,cast,cast']
  have mlo : 2≤M := by dsimp [M]; nlinarith
  change M-1 ≤ 2*U
  rcases sign with pos|neg
  · rw [pos,mul_one] at left
    have md : 2*U ≡ 1 [MOD M] := (ZMod.natCast_eq_natCast_iff _ _ _).mp (by push_cast; exact left)
    by_contra! bad
    change (2*U)%M=1%M at md
    rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at md
    omega
  · rw [neg,mul_neg_one] at left
    have zero : ((2*U+1:ℕ):ZMod M)=0 := by push_cast; linear_combination -left
    have dv := (ZMod.natCast_eq_zero_iff _ _).mp zero
    have := Nat.le_of_dvd (by omega) dv
    omega

private theorem progression_count {m P : ℕ} (T : Finset ℕ) (mp : 0<m)
    (sp : ∀ p∈T, 1<p ∧ p≤P ∧ m∣p-1) : T.card ≤ (P-1)/m := by
  refine (Finset.card_le_card_of_injOn (s:=T) (t:=Finset.Icc 1 ((P-1)/m))
    (fun p => (p-1)/m) ?_ ?_).trans (by simp)
  · intro p hp
    obtain ⟨lo,hi,dv⟩ := sp p hp
    exact Finset.mem_Icc.mpr ⟨(Nat.le_div_iff_mul_le mp).mpr (by simpa using Nat.le_of_dvd (by omega) dv),
      Nat.div_le_div_right (by omega)⟩
  · intro p hp q hq eq
    have pd := Nat.div_mul_cancel (sp p hp).2.2
    have qd := Nat.div_mul_cancel (sp q hq).2.2
    change (p-1)/m=(q-1)/m at eq
    rw [eq] at pd
    have := (sp p hp).1
    have := (sp q hq).1
    omega

/-- A large product in a single progression yields an explicit bound on the maximum. -/
theorem nondonor_max {m z : ℕ} {T : Finset ℕ} (zl : 3≤z) (ml : 0<m)
    (large : z^2-1 ≤ 2*(∏ p ∈ T, p))
    (prog : ∀ p∈T, 1<p ∧ m∣p-1) :
    ∃ p ∈ T, z^2-1 ≤ 2*p^((p-1)/m) := by
  have ne : T.Nonempty := by
    by_contra em
    rw [Finset.not_nonempty_iff_eq_empty] at em
    rw [em] at large
    norm_num at large
    have : 4 ≤ z^2 := by nlinarith
    omega
  let P := T.max' ne
  have hit : P∈T := Finset.max'_mem _ _
  have hp := (prog P hit).1
  have bound := Finset.prod_le_pow_card T id P (fun x hx => Finset.le_max' _ x hx)
  have card := progression_count (P:=P) T ml (fun p h => ⟨(prog p h).1, Finset.le_max' _ p h,(prog p h).2⟩)
  exact ⟨P,hit,large.trans (Nat.mul_le_mul_left _ (bound.trans (Nat.pow_le_pow_right (by omega) card)))⟩


/-- Each prime in the pure component is simple. A prime that sends a copy back
to z must send at least two, since its binary cost is exactly one. -/
private theorem prime_spec {n w z h u p : ℕ} (cand : n ∈ Erdos1052H2Audit.candidates)
    (hS : ∀ t, t∈({3967,w,z}:Finset ℕ) ↔ t.Prime ∧ t≠2 ∧ t^2∣n)
    (wm : w%3=1) (zm : z%3=2) (uf : Odd u)
    (g : n.factorization z=2^h*u) (hr : 3967<2^(h+1)) (hw : w<2^(h+1))
    (pp : p.Prime) (p2 : p≠2) (row : p∣z^(2^h)+1) :
    p∈simple n ∧ 3*2^(h+1)∣p-1 ∧ (z∣p+1 → z^2∣p+1) ∧ p∣1+z^(n.factorization z) := by
  obtain ⟨perf,sevenS,_⟩ := candidate_data cand
  obtain ⟨zp,z2,zsq⟩ := (hS z).mp (by simp)
  have zr := Nat.mem_primeFactors.mpr ⟨zp,(dvd_pow_self z (by decide : 2≠0)).trans zsq,perf.2.ne'⟩
  have dv := dyadic_order pp p2 row
  have lo := Nat.le_of_dvd (by have := pp.two_le; omega) dv
  have pd : p∣1+z^(n.factorization z) := by
    rw [g,pow_mul,Nat.add_comm]
    exact row.trans (by simpa only [one_pow] using uf.nat_add_dvd_pow_add_pow (z^(2^h)) 1)
  have entire := Finset.dvd_prod_of_mem (fun t => 1+t^n.factorization t) zr
  rw [perf.1] at entire
  have cop := (Nat.coprime_two_left.mpr (pp.odd_of_ne_two p2)).symm
  have pn := cop.dvd_of_dvd_mul_left (pd.trans entire)
  have ps : p∈simple n := by
    apply simple_of_dvd perf.2.ne' hS pp p2 pn
    simp only [Finset.mem_insert,Finset.mem_singleton]
    rintro (rfl|rfl|rfl) <;> first | omega | exact pp.not_dvd_one ((Nat.dvd_add_right (dvd_pow_self p (by positivity : 2^h≠0))).mp row)
  have mod3 := simple_mod_three perf sevenS ps (by omega) (by omega)
  have d3 : 3∣p-1 := by omega
  have prod := (show Nat.Coprime 3 (2^(h+1)) from (by decide : Nat.Coprime 3 2).pow_right _).mul_dvd_of_dvd_of_dvd d3 dv
  refine ⟨ps,prod,?_,pd⟩
  intro back
  by_contra no
  have one : (1+p).factorization z=1 := by
    have bound := zp.factorization_pos_of_dvd (by omega : 1+p≠0) (by simpa [Nat.add_comm] using back)
    have less : ¬2≤(1+p).factorization z := by
      intro le
      exact no (by simpa [Nat.add_comm] using (zp.pow_dvd_iff_le_factorization (by omega : 1+p≠0)).mpr le)
    omega
  have out : p∉seven := by
    intro s
    simp [seven] at s
    omega
  have cost := Erdos1052FermatShallow.single_cost perf hS wm zm sevenS (Finset.mem_sdiff.mpr ⟨ps,out⟩) one
  have four := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : 1+p≠0)).mpr cost
  have hpos : 1≤h := by
    by_contra! bad
    have hh : h=0 := by omega
    norm_num [hh] at hr
  have four' : 4 ∣ p-1 := (pow_dvd_pow 2 (show 2≤h+1 by omega)).trans dv
  change 4∣1+p at four
  omega

/-- Applied to the actual candidate, a non-donating simple divisor of the pure
seed component has the indicated lower bound, without a cap on v_z(n). -/
theorem large_seed_nondonor {n w z h u : ℕ} (cand : n ∈ Erdos1052H2Audit.candidates)
    (hS : ∀ t, t∈({3967,w,z}:Finset ℕ) ↔ t.Prime ∧ t≠2 ∧ t^2∣n)
    (wm : w%3=1) (zm : z%3=2) (uf : Odd u)
    (g : n.factorization z=2^h*u) (hr : 3967<2^(h+1)) (hw : w<2^(h+1)) :
    ∃ p ∈ simple n, p∣z^(2^h)+1 ∧ p∣1+z^(n.factorization z) ∧ ¬z∣p+1 ∧
      3*2^(h+1)∣p-1 ∧ z^2-1 ≤ 2*p^((p-1)/(3*2^(h+1))) := by
  obtain ⟨perf,_,_⟩ := candidate_data cand
  obtain ⟨zp,z2,zsq⟩ := (hS z).mp (by simp)
  let C := (z^(2^h)+1)/2
  let T := C.primeFactors
  have hpos : 1≤h := by
    by_contra! bad
    have hh : h=0 := by omega
    norm_num [hh] at hr
  have kl : 2≤2^h := by simpa using (Nat.pow_le_pow_right (by decide : 0<2) hpos)
  have zo := zp.odd_of_ne_two z2
  have evenpow : Even (2^h) := Even.pow_of_ne_zero (by decide : Even (2:ℕ)) (by omega)
  obtain ⟨i,ei⟩ := evenpow
  obtain ⟨j,ej⟩ := zo.pow (n:=i)
  have two : (z^(2^h)+1)%4=2 := by rw [ei,pow_add,ej]; ring_nf; omega
  have row : 2*C=z^(2^h)+1 := by dsimp [C]; omega
  have cd : C∣z^(2^h)+1 := ⟨2,by rw [←row,Nat.mul_comm]⟩
  have cn : C≠0 := by have := Nat.one_le_pow (2^h) z zp.pos; omega
  have p2 (p : ℕ) (dp : p∣C) : p≠2 := by rintro rfl; omega
  have sf : Squarefree C := by
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro p pp ds
    have dc := (dvd_mul_right p p).trans ds
    obtain ⟨ps,_,_,pd⟩ := prime_spec cand hS wm zm uf g hr hw pp (p2 p dc) (dc.trans cd)
    have rowD : z^(2^h)+1 ∣ 1+z^(n.factorization z) := by
      rw [g,pow_mul,Nat.add_comm 1 _]
      simpa only [one_pow] using uf.nat_add_dvd_pow_add_pow (z^(2^h)) 1
    have zm := Nat.mem_primeFactors.mpr ⟨zp,(dvd_pow_self z (by decide : 2≠0)).trans zsq,perf.2.ne'⟩
    have bound := Erdos1052SeedFactors.valuation_sum perf (p2 p dc)
    rw [(mem_simple ps).2.2] at bound
    have low := (pp.pow_dvd_iff_le_factorization (by positivity : 1+z^n.factorization z ≠ 0)).mp
      (by simpa only [pow_two] using (ds.trans cd).trans rowD : p^2∣1+z^n.factorization z)
    have le := Finset.single_le_sum (f:=fun t => (1+t^n.factorization t).factorization p)
      (fun t _ => Nat.zero_le _) zm
    omega
  have S (p : ℕ) (hp : p∈T) := prime_spec cand hS wm zm uf g hr hw
    (Nat.prime_of_mem_primeFactors hp) (p2 p (Nat.dvd_of_mem_primeFactors hp)) ((Nat.dvd_of_mem_primeFactors hp).trans cd)
  have zl := zp.two_le
  have prod := nondonor_product T row kl (by omega) (Nat.prod_primeFactors_of_squarefree sf)
    (fun p hp => (S p hp).2.2.1)
  obtain ⟨p,hp,bound⟩ := nondonor_max (by omega : 3≤z) (by positivity : 0<3*2^(h+1)) prod
    (fun p hp => ⟨(Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).one_lt, (S p (Finset.mem_filter.mp hp).1).2.1⟩)
  obtain ⟨ht,nd⟩ := Finset.mem_filter.mp hp
  exact ⟨p,(S p ht).1,(Nat.dvd_of_mem_primeFactors ht).trans cd,(S p ht).2.2.2,nd,(S p ht).2.1,bound⟩

#print axioms large_seed_nondonor

/-- A version indexed only by the H2 quantities a,w,z in the large Fermat branch.
The displayed integer inequality bounds the largest root in the progression 1 mod 6a. -/
theorem candidate_fermat_nondonor {n w z : ℕ} (cand : n ∈ Erdos1052H2Audit.candidates)
    (hS : ∀ t, t∈({3967,w,z}:Finset ℕ) ↔ t.Prime ∧ t≠2 ∧ t^2∣n)
    (wm : w%3=1) (zm : z%3=2) (hz : z=2^n.factorization 2+1)
    (large : 65536≤n.factorization 2) (wbound : w≤44089) :
    ∃ p ∈ simple n, p∣1+z^(n.factorization z) ∧ ¬z∣p+1 ∧
      6*n.factorization 2∣p-1 ∧ z^2-1 ≤ 2*p^((p-1)/(6*n.factorization 2)) := by
  obtain ⟨zp,z2,zsq⟩ := (hS z).mp (by simp)
  obtain ⟨perf,sevenS,_,data⟩ := candidate_data cand
  obtain ⟨_,glo,ge⟩ := data z zp z2 zsq zm
  have an : n.factorization 2 ≠ 0 := by omega
  obtain ⟨t,atpow⟩ := Nat.pow_of_pow_add_prime (by decide : 1 < 2) an (hz ▸ zp)
  obtain ⟨h,u,uo,expo⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : n.factorization z ≠ 0)
  have hh : 1 ≤ h := by
    by_contra! h0
    have : h = 0 := by omega
    rw [this,pow_zero,one_mul] at expo
    obtain ⟨v,hv⟩ := uo
    obtain ⟨j,hj⟩ := ge
    omega
  have zbig : 19<z := by
    have big := Nat.pow_le_pow_right (n:=2) (by decide : 0<2) (show 5≤n.factorization 2 by omega)
    rw [hz]
    norm_num at big
    omega
  have th := Erdos1052FermatPrimeGrowth.layer_le perf hS wm sevenS zbig
    (hz.trans (by rw [atpow])) hh uo expo
  have ab := Nat.pow_le_pow_right (n:=2) (by decide : 0<2) th
  have am : n.factorization 2 ≤ 2^h := atpow ▸ ab
  have dr : 3967 < 2^(h+1) := by rw [pow_succ]; omega
  have dw : w < 2^(h+1) := by rw [pow_succ]; omega
  obtain ⟨p,ps,_,root,nd,direct,bound⟩ := large_seed_nondonor cand hS wm zm uo expo dr dw
  have factors : 6*n.factorization 2 ∣ 3*2^(h+1) := by
    rw [atpow,pow_succ,show 3*(2^h*2)=6*2^h by ring]
    exact Nat.mul_dvd_mul_left _ (pow_dvd_pow 2 th)
  have rel := Nat.le_of_dvd (by positivity : 0<3*2^(h+1)) factors
  have pos : 0<p := (Nat.prime_of_mem_primeFactors (mem_simple ps).1).pos
  have exp : (p-1)/(3*2^(h+1)) ≤ (p-1)/(6*n.factorization 2) := Nat.div_le_div_left rel (by omega)
  exact ⟨p,ps,root,nd,factors.trans direct,bound.trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right pos exp))⟩

#print axioms candidate_fermat_nondonor

end Erdos1052H2SeedNondonor
