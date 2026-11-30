import H2ExponentCertificates
import H2MixedExponentSixteen
import H2SeedForest
import PairModThree
import Mathlib.NumberTheory.Multiplicity
import Mathlib.NumberTheory.Fermat

/-! Valuations at the exceptional prime in the binary and fixed-seed rows. -/
namespace Erdos1052LayerCuts
open Erdos1052H2Supply Erdos1052H2Supply.Support Erdos1052H2PairModThree
open Erdos1052H2Audit Erdos1052H2SeedForest Erdos1052H2ExponentCert

set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
set_option exponentiation.threshold 1024

/-- Minimum possible prime factor in this Fermat layer. -/
def lower (t : ℕ) := 2^(t+2)+1

theorem factor_lower {t p : ℕ} (ht : 1 < t) (hp : p.Prime)
    (hd : p ∣ Nat.fermatNumber t) : lower t ≤ p := by
  obtain ⟨k,hk⟩ := Nat.fermat_primeFactors_one_lt t p ht hp hd
  cases k with
  | zero => simp at hk; have := hp.two_le; omega
  | succ k => unfold lower; rw [hk,Nat.succ_mul]; omega

private theorem five_lt_layer_factor {t p : ℕ} (ht : 1<t) (hp : p.Prime)
    (hd : p ∣ Nat.fermatNumber t) : 5<p := by
  have lo := factor_lower ht hp hd
  have h : 2^3 ≤ (2:ℕ)^(t+2) := Nat.pow_le_pow_right (by decide) (by omega)
  unfold lower at lo
  omega

/-- On all the possible nonseed repeated bases, 2^16 has odd order. -/
private def oddExponent (p : ℕ) := (p-1) / Nat.gcd (p-1) 65536

private def oddOrderTest (p : ℕ) := decide
  (Odd (oddExponent p) ∧ ¬p ∣ 2 ∧ oddExponent p < 2^16 ∧
    modularPower p 16 65536 (oddExponent p) = 1)

private theorem nonseed_orders :
    (3967 :: Erdos1052MixedCandidates.survivors).all oddOrderTest = true := by decide +kernel

private theorem nonseed_misses_binary {p a : ℕ} (mem : p ∈ 3967 :: Erdos1052MixedCandidates.survivors)
    (ha : 16 ∣ a) : ¬p ∣ 2^a+1 := by
  obtain ⟨odd,noTwo,bound,checked⟩ := of_decide_eq_true (List.all_eq_true.mp nonseed_orders p mem)
  obtain ⟨b,rfl⟩ := ha
  intro hit
  let o := oddExponent p
  have one : 65536^o ≡ 1 [MOD p] := by
    simpa only [o,checked] using (modularPower_modEq p 16 65536 _ bound).symm
  have raised : p ∣ (2^(16*b))^o+1 :=
    hit.trans (by simpa [o] using odd.nat_add_dvd_pow_add_pow (2^(16*b)) 1)
  have eq : (2^(16*b))^o = (65536^o)^b := by
    calc
      _ = ((2:ℕ)^16)^(b*o) := by rw [pow_mul 2 16,pow_mul (2^16) b]
      _ = _ := by rw [Nat.mul_comm b o,pow_mul] <;> rfl
  rw [eq] at raised
  have red : (65536^o)^b+1 ≡ 2 [MOD p] := by simpa only [one_pow] using (one.pow b).add_right 1
  change ((65536^o)^b+1)%p = 2%p at red
  exact noTwo (Nat.dvd_of_mod_eq_zero (red.symm.trans (Nat.mod_eq_zero_of_dvd raised)))

/-- Arithmetic support shared by the valuation proof and the finite layer exclusions. -/
structure LayerSupport (n t : ℕ) where
  binary : 2^(padicValNat 2 n)+1 ∣ 2*n
  layer : Nat.fermatNumber t ∣ 2*n
  seed : ℕ
  seed_prime : seed.Prime
  seed_dvd : seed ∣ Nat.fermatNumber t
  lower_seed : lower t ≤ seed
  seed_mod : seed % 3 = 2
  exceptional : ∀ q, q.Prime → q ∣ 2*n → q ≠ 2 → q ≠ 5 → q % 3 = 2 → q = seed
  shift_of_dvd : ∀ p, p.Prime → p ∣ 2*n → 44089 < p → p%3=1 →
    p+1 ∣ 2*n ∧ ¬5 ∣ p+1 ∧ ¬7 ∣ p+1 ∧ ¬31 ∣ p+1
  simple_binary : ∀ p, p.Prime → p ∣ 2^(padicValNat 2 n)+1 → p≠seed → p∈simple n
  small : ∀ q, q.Prime → q ∣ 2*n → q < 152 →
    q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31

theorem LayerSupport.shift {n t : ℕ} (s : LayerSupport n t) (p : ℕ) (pp : p.Prime)
    (pd : p ∣ Nat.fermatNumber t) (big : 44089 < p) (pm : p%3=1) :
    p+1 ∣ 2*n ∧ ¬5 ∣ p+1 ∧ ¬7 ∣ p+1 ∧ ¬31 ∣ p+1 :=
  s.shift_of_dvd p pp (pd.trans s.layer) big pm

theorem candidate_layer_support {n t m : ℕ} (cand : n ∈ candidates) (ht : 1 < t)
    (ha : padicValNat 2 n = 2^t*m) (odd : Odd m) : Nonempty (LayerSupport n t) := by
  obtain ⟨perf,sevenIn,_⟩ := candidate_data cand
  obtain ⟨_,_,S,hS,hadm,hcap,_,h3,h5,h7,h19,hN,h16,h64,h31,hsmall,h607,h223,_,h991,_,_,
    _,_,_,_,h31source,h3e,hx,hlo,hhi,hgap,_⟩ := cand
  obtain ⟨_,_,z,w,mem,eq,_,_,_,_,_,zm,wm,_⟩ := Erdos1052H2Finite.classified perf
    hS hadm hcap h3 h5 h7 h19 h31 h223 h607 hN h16 h64 hsmall h991 hx hlo hhi hgap h31source
  have to_n {q : ℕ} (qp : q.Prime) (q2 : q ≠ 2) (hd : q ∣ 2*n) : q ∣ n :=
    (qp.dvd_mul.mp hd).resolve_left (fun h => q2 ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp h))
  have exc (q : ℕ) (qp : q.Prime) (hd : q ∣ 2*n) (q2 : q ≠ 2) (q5 : q ≠ 5) (qm : q%3=2) :
      q=z := only_seed perf hS eq wm sevenIn qp (to_n qp q2 hd) q2 q5 qm
  have binary : 2^(padicValNat 2 n)+1 ∣ 2*n := by
    clear * - perf ha odd
    have hpos : 0 < padicValNat 2 n := by rw [ha]; exact Nat.mul_pos (by positivity) (Nat.pos_of_ne_zero (fun hm => (by decide : ¬Odd (0:ℕ)) (hm ▸ odd)))
    have fpos : 0 < n.factorization 2 := by rwa [Nat.factorization_def n Nat.prime_two]
    have htwo : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
      ⟨Nat.prime_two,(Nat.prime_two.dvd_iff_one_le_factorization perf.2.ne').mpr fpos,perf.2.ne'⟩
    have full := Finset.dvd_prod_of_mem (fun q => 1+q^n.factorization q) htwo
    rw [perf.1,Nat.factorization_def n Nat.prime_two,Nat.add_comm] at full
    exact full
  have layer : Nat.fermatNumber t ∣ 2*n := by
    apply dvd_trans _ binary
    rw [ha]
    simpa [Nat.fermatNumber,pow_mul] using odd.nat_add_dvd_pow_add_pow (2^(2^t)) 1
  have f3 : Nat.fermatNumber t % 3 = 2 := by
    clear * - ht
    have h0 : 0 ∈ Finset.range t := Finset.mem_range.mpr (by omega)
    have h3 : 3 ∣ ∏ i ∈ Finset.range t, Nat.fermatNumber i :=
      Finset.dvd_prod_of_mem Nat.fermatNumber h0
    rw [Nat.fermatNumber_eq_prod_add_two]
    clear * - h3
    omega
  obtain ⟨r,rp,rd,rm⟩ := witness_prime f3
  have lr := factor_lower ht rp rd
  have big := five_lt_layer_factor ht rp rd
  have rz := exc r rp (rd.trans layer) (by clear * - big; omega) (by clear * - big; omega) rm
  have wz : w ≤ 44089 := of_decide_eq_true (List.all_eq_true.mp
    (by decide : Erdos1052MixedCandidates.survivors.all (fun u => decide (u ≤ 44089)) = true) w mem)
  refine ⟨⟨binary,layer,z,rz ▸ rp,rz ▸ rd,rz ▸ lr,zm,exc,?_,?_,?_⟩⟩
  · intro p pp pd big pm
    have pout : p ∉ S := by rw [eq]; clear * - big pm zm wz; simp only [Finset.mem_insert,Finset.mem_singleton]; omega
    have p2 : p ≠ 2 := by clear * - big; omega
    have ps := simple_of_dvd perf.2.ne' hS pp p2 (to_n pp p2 pd) pout
    have outside : p ∉ seven := by clear * - big; simp [seven]; omega
    have sat := saturated perf sevenIn (by clear * - h3e; omega) h31source ps outside
    exact ⟨Erdos1052SeedFactors.simple_shift_dvd perf ps,sat.2.1,sat.2.2.1,sat.2.2.2.2⟩
  · intro p pp pd pz
    have pos : 0 < padicValNat 2 n := by rw [ha]; exact Nat.mul_pos (by positivity) odd.pos
    have p2 : p≠2 := by
      rintro rfl
      have even := dvd_pow_self 2 pos.ne'
      clear * - even pd
      omega
    have pout : p ∉ S := by
      rw [eq]
      simp only [Finset.mem_insert,Finset.mem_singleton]
      rintro (rfl | rfl | h)
      · exact nonseed_misses_binary (List.mem_cons_self ..) h16 pd
      · exact nonseed_misses_binary (List.mem_cons_of_mem _ mem) h16 pd
      · exact pz h
    exact simple_of_dvd perf.2.ne' hS pp p2 (to_n pp p2 (pd.trans binary)) pout
  · intro q qp qd qsmall
    by_cases q2 : q=2
    · exact Or.inl q2
    · exact hsmall q qp (to_n qp q2 qd) qsmall

/-- Under the unique exceptional prime condition, an odd cofactor exponent
cannot introduce an additional copy of that prime into the binary row. -/
theorem candidate_binary_seed_valuation {n t m z : ℕ} (cand : n ∈ candidates)
    (ht : 1 < t) (ha : padicValNat 2 n = 2^t*m) (hm : Odd m)
    (zp : z.Prime) (zm : z%3=2) (zd : z ∣ Nat.fermatNumber t) :
    ¬ z ∣ m ∧ padicValNat z (2^(padicValNat 2 n)+1) = padicValNat z (Nat.fermatNumber t) := by
  obtain ⟨s⟩ := candidate_layer_support cand ht ha hm
  have big := five_lt_layer_factor ht zp zd
  have ident := s.exceptional z zp (zd.trans s.layer) (by omega) (by omega) zm
  let b : ℕ := 2^(2^t)
  change z ∣ b+1 at zd
  have nb : ¬ z ∣ b := fun h => zp.not_dvd_one ((Nat.dvd_add_iff_right h).mpr zd)
  let : Fact z.Prime := ⟨zp⟩
  have zo := zp.odd_of_ne_two (by omega)
  have stable : ¬z ∣ m := by
    rintro ⟨k,hk⟩
    have ko : Odd k := by
      apply Nat.odd_iff.mpr
      by_contra h
      have ek : 2 ∣ k := by omega
      have : 2 ∣ m := hk ▸ ek.trans (dvd_mul_left k z)
      obtain ⟨j,hj⟩ := hm
      omega
    have inner : b^z+1 ∣ 2*n := by
      apply dvd_trans _ s.binary
      rw [ha,hk,pow_mul,pow_mul]
      simpa [b] using ko.nat_add_dvd_pow_add_pow (b^z) 1
    obtain ⟨D,hd⟩ : b+1 ∣ b^z+1 := by simpa using zo.nat_add_dvd_pow_add_pow b 1
    have Dpos : D ≠ 0 := by intro e; simp [e] at hd
    have Dn : D ∣ 2*n := (hd ▸ dvd_mul_left D (b+1)).trans inner
    have Dval : padicValNat z D = 1 := by
      have v := padicValNat.pow_add_pow zo zd nb zo
      simp only [one_pow, padicValNat_self] at v
      rw [hd,padicValNat.mul (by positivity) Dpos] at v
      omega
    have vz : z ∣ D := dvd_of_one_le_padicValNat (by omega)
    have noSq : ¬z^2 ∣ D := fun sq => by
      have := (padicValNat_dvd_iff_le Dpos).mp sq
      omega
    have sh : b = 16^(2^(t-2)) := by
      dsimp [b]
      conv_lhs => rw [show t = 2+(t-2) by omega, pow_add, pow_mul]
      rfl
    have residue (M : ℕ) (h : 16 ≡ 1 [MOD M]) : 2 ≡ 2*D [MOD M] := by
      have u : b ≡ 1 [MOD M] := by simpa only [sh,one_pow] using h.pow (2^(t-2))
      calc
        2 ≡ b^z+1 [MOD M] := by simpa using ((u.pow z).add_right 1).symm
        _ = (b+1)*D := hd
        _ ≡ 2*D [MOD M] := by simpa using (u.add_right 1).mul_right D
    have a3 := residue 3 (by decide)
    have a5 := residue 5 (by decide)
    change 2%3 = (2*D)%3 at a3
    change 2%5 = (2*D)%5 at a5
    have no2 : ¬2 ∣ D := by
      intro evenD
      have evenRow := evenD.trans (hd ▸ dvd_mul_left D (b+1))
      have eb : 2 ∣ b := dvd_pow_self 2 (by positivity : 2^t ≠ 0)
      have ep : 2 ∣ b^z := eb.trans (dvd_pow_self b zp.ne_zero)
      omega
    have all := (all_divisors_one_iff_not_sq_dvd (by omega : D%3=1) zm
      (fun q qp qD q3 => (s.exceptional q qp (qD.trans Dn) (fun e => no2 (e ▸ qD))
        (fun e => (by omega : ¬5 ∣ D) (e ▸ qD)) q3).trans ident.symm)).2 noSq
    have := all z vz
    omega
  refine ⟨stable,?_⟩
  rw [ha,pow_mul]
  simpa only [one_pow,padicValNat.eq_zero_of_not_dvd stable,add_zero,b,Nat.fermatNumber] using
    padicValNat.pow_add_pow zo zd nb hm

/-- Every actual layer has a prime witnessing the valuation identity. -/
theorem exists_stable_binary_seed {n t m : ℕ} (cand : n ∈ candidates) (ht : 1<t)
    (ha : padicValNat 2 n = 2^t*m) (hm : Odd m) :
    ∃ z : ℕ, z.Prime ∧ z%3=2 ∧ z ∣ Nat.fermatNumber t ∧ ¬z ∣ m ∧
      padicValNat z (2^(padicValNat 2 n)+1) = padicValNat z (Nat.fermatNumber t) := by
  obtain ⟨s⟩ := candidate_layer_support cand ht ha hm
  exact ⟨s.seed,s.seed_prime,s.seed_mod,s.seed_dvd,
    candidate_binary_seed_valuation cand ht ha hm s.seed_prime s.seed_mod s.seed_dvd⟩

theorem layer_four_binary_valuation {n m : ℕ} (cand : n ∈ candidates)
    (ha : padicValNat 2 n = 2^4*m) (hm : Odd m) :
    ¬65537 ∣ m ∧ padicValNat 65537 (2^(padicValNat 2 n)+1) = 1 := by
  let : Fact (Nat.Prime 65537) := ⟨by norm_num⟩
  have h := candidate_binary_seed_valuation cand (by decide : 1 < 4) ha hm
    (Fact.out : Nat.Prime 65537) (by decide) (dvd_refl 65537 : 65537 ∣ Nat.fermatNumber 4)
  exact ⟨h.1,h.2.trans (padicValNat_self (p := 65537))⟩

/-- When a power of two gives -1 in the prime field, every exponent giving
-1 is that same power of two times an odd integer. -/
private theorem odd_multiple_of_hit {u : ZMod 65537} {h f : ℕ}
    (first : u^(2^h) = -1) (hit : u^f = -1) : ∃ k, Odd k ∧ f=2^h*k := by
  have neg : (-1 : ZMod 65537) ≠ 1 := by decide
  have whole : u^(2^(h+1))=1 := by rw [pow_succ,pow_mul,first]; norm_num
  have ord : orderOf u = 2^(h+1) := orderOf_eq_prime_pow (first ▸ neg) whole
  have twice : u^(f*2)=1 := by rw [pow_mul,hit]; norm_num
  have dv := orderOf_dvd_of_pow_eq_one twice
  rw [ord,pow_succ] at dv
  obtain ⟨k,eq⟩ := dv
  have fk : f=2^h*k := by
    rw [Nat.mul_right_comm (2^h) 2 k] at eq
    omega
  refine ⟨k,?_,fk⟩
  apply Nat.odd_iff.mpr
  by_contra b
  obtain ⟨j,hj⟩ : 2 ∣ k := by omega
  rw [fk,pow_mul,first,hj,pow_mul] at hit
  exact neg (by simpa using hit.symm)

private theorem field_hit {w f : ℕ} (hit : 65537 ∣ w^f+1) :
    (w : ZMod 65537)^f = -1 := by
  have zero := (ZMod.natCast_eq_zero_iff _ _).mpr hit
  push_cast at zero
  exact eq_neg_of_add_eq_zero_left zero

/-- In any classified layer, a row x+1 with x one modulo sixty cannot
contain just one copy of its exceptional prime. -/
theorem candidate_shift_forces_seed_square {n t m z x : ℕ} (cand : n ∈ candidates)
    (ht : 1<t) (ha : padicValNat 2 n = 2^t*m) (hm : Odd m)
    (zp : z.Prime) (zm : z%3=2) (zd : z ∣ Nat.fermatNumber t)
    (res : x%60=1) (row : x+1 ∣ 2*n) (hit : z ∣ x+1) : z^2 ∣ x+1 := by
  obtain ⟨s⟩ := candidate_layer_support cand ht ha hm
  have big := five_lt_layer_factor ht zp zd
  have ident := s.exceptional z zp (zd.trans s.layer) (by omega) (by omega) zm
  let D := (x+1)/2
  have split : x+1=2*D := by dsimp [D]; omega
  have sub : D ∣ x+1 := split ▸ dvd_mul_left D 2
  have hv : z ∣ D := by
    rw [split] at hit
    exact (zp.dvd_mul.mp hit).resolve_left (fun h =>
      (by omega : z≠2) ((Nat.prime_dvd_prime_iff_eq zp Nat.prime_two).mp h))
  have D3 : D%3=1 := by dsimp [D]; omega
  have D2 : ¬2 ∣ D := by dsimp [D]; omega
  have D5 : ¬5 ∣ D := by dsimp [D]; omega
  by_contra nosq
  have all := (all_divisors_one_iff_not_sq_dvd D3 zm (fun q qp qD q3 =>
    (s.exceptional q qp (qD.trans (sub.trans row)) (fun e => D2 (e ▸ qD))
      (fun e => D5 (e ▸ qD)) q3).trans ident.symm)).2 (fun sq => nosq (sq.trans sub))
  have := all z hv
  omega

/-- A repeated w-row supplying the exceptional prime must meet the
Wieferich congruence at z, even when the layer and z both vary. -/
theorem candidate_repeated_supplier_wieferich {n t m w z : ℕ}
    (cand : n ∈ candidates) (ht : 1<t) (ha : padicValNat 2 n=2^t*m) (hm : Odd m)
    (hs : ∀ q, q ∈ ({3967,w,z} : Finset ℕ) ↔ q.Prime ∧ q≠2 ∧ q^2∣n)
    (wm : w%3=1) (zm : z%3=2) (zd : z ∣ Nat.fermatNumber t)
    (hit : z ∣ w^(n.factorization w)+1) : w^(z-1) ≡ 1 [MOD z^2] := by
  obtain ⟨wp,w2,wsq⟩ := (hs w).mp (by simp)
  obtain ⟨zp,z2,_⟩ := (hs z).mp (by simp)
  let : Fact z.Prime := ⟨zp⟩
  let u : ZMod z := w
  let f := n.factorization w
  have neg : (-1 : ZMod z) ≠ 1 := by
    intro e
    have two : (2 : ZMod z)=0 := by linear_combination -e
    have dv := (ZMod.natCast_eq_zero_iff 2 z).mp (by simpa using two)
    exact z2 ((Nat.prime_dvd_prime_iff_eq zp Nat.prime_two).mp dv)
  have nonzero : u ≠ 0 := by
    intro e
    have same := (Nat.prime_dvd_prime_iff_eq zp wp).mp ((ZMod.natCast_eq_zero_iff w z).mp e)
    omega
  have hitField : u^f = -1 := by
    have h := (ZMod.natCast_eq_zero_iff _ _).mpr hit
    push_cast at h
    exact eq_neg_of_add_eq_zero_left h
  have divides := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nonzero)
  have ordPos := Nat.pos_of_dvd_of_pos divides (show 0<z-1 by have := zp.two_le; omega)
  let d := f % orderOf u
  let k := f / orderOf u
  have hitD : u^d = -1 := (pow_mod_orderOf u f).trans hitField
  have nonzeroD : d ≠ 0 := fun e => neg (by simpa [e] using hitD.symm)
  have twice : u^(2*d) = 1 := by rw [Nat.mul_comm 2 d,pow_mul,hitD]; norm_num
  have ordEq : 2*d = orderOf u := Nat.eq_of_dvd_of_lt_two_mul
    (by omega) (orderOf_dvd_of_pow_eq_one twice) (by have := Nat.mod_lt f ordPos; dsimp [d]; omega)
  have fk : f=d*(2*k+1) := calc
    f = d + orderOf u*k := (Nat.mod_add_div f (orderOf u)).symm
    _ = d + (2*d)*k := congrArg (fun v => d+v*k) ordEq.symm
    _ = _ := by ring
  have four : 4 ∣ f := dvd_trans (by decide : 4 ∣ 16)
    (Erdos1052H2Sieve.candidate_sixteen_dvd_w_exponent cand hs zm)
  have fourD : 4 ∣ d := by
    have mod4 : ((d%4)*((2*k+1)%4))%4=0 := by
      rw [← Nat.mul_mod,← fk]; exact Nat.mod_eq_zero_of_dvd four
    have test : ∀ a b : Fin 4, a.val*b.val%4=0 → b.val%2=1 → a.val=0 := by decide
    exact Nat.dvd_of_mod_eq_zero (test ⟨d%4,Nat.mod_lt _ (by decide)⟩
      ⟨(2*k+1)%4,Nat.mod_lt _ (by decide)⟩ mod4 (by dsimp; omega))
  have fourth : w^4 ≡ 1 [MOD 60] := by
    have n2 : ¬2 ∣ w := fun h => w2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two wp).mp h).symm
    have n5 : ¬5 ∣ w := fun h => by
      have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) wp).mp h
      omega
    have test : ∀ a : Fin 60, a.val%2≠0 → a.val%3=1 → a.val%5≠0 →
        a.val^4%60=1 := by decide
    change w^4%60=1
    rw [Nat.pow_mod]
    exact test ⟨w%60,Nat.mod_lt _ (by decide)⟩ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
  have wd : w^d%60=1 := by
    obtain ⟨j,hj⟩ := fourD
    rw [hj,pow_mul]
    simpa only [Nat.ModEq,one_pow,Nat.mod_eq_of_lt (by decide : 1 < 60)] using fourth.pow j
  have row : w^d+1 ∣ 2*n := by
    have perf := (candidate_data cand).1
    have pn := (dvd_pow_self w (by decide : 2 ≠ 0)).trans wsq
    have mem := Nat.mem_primeFactors.mpr ⟨wp,pn,perf.2.ne'⟩
    have full := Finset.dvd_prod_of_mem (fun q => 1+q^n.factorization q) mem
    rw [perf.1,Nat.add_comm 1] at full
    apply dvd_trans _ full
    change w^d+1 ∣ w^f+1
    rw [fk,pow_mul]
    simpa only [one_pow] using (show Odd (2*k+1) from ⟨k,rfl⟩).nat_add_dvd_pow_add_pow (w^d) 1
  have seed : z ∣ w^d+1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    simpa only [Nat.cast_add,Nat.cast_pow,Nat.cast_one] using
      (show u^d+1=0 by rw [hitD]; simp)
  have sq := candidate_shift_forces_seed_square cand ht ha hm zp zm zd wd row seed
  have lift : (w : ZMod (z^2))^d = -1 := by
    have zero := (ZMod.natCast_eq_zero_iff _ _).mpr sq
    push_cast at zero
    exact eq_neg_of_add_eq_zero_left zero
  have period : 2*d ∣ z-1 := ordEq.symm ▸ divides
  obtain ⟨j,hj⟩ := period
  have result : (w : ZMod (z^2))^(z-1)=1 := by
    rw [hj,pow_mul,Nat.mul_comm 2 d,pow_mul,lift]; simp
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa only [Nat.cast_pow,Nat.cast_one] using result)

private theorem no_repeated_row {n m w h f : ℕ} (cand : n ∈ candidates)
    (ha : padicValNat 2 n = 2^4*m) (hm : Odd m)
    (first : (w : ZMod 65537)^(2^h) = -1)
    (res : w^(2^h) % 60 = 1) (nosq : ¬65537^2 ∣ w^(2^h)+1)
    (row : w^f+1 ∣ 2*n) : ¬65537 ∣ w^f+1 := by
  intro hit
  obtain ⟨k,ko,fk⟩ := odd_multiple_of_hit first (field_hit hit)
  let x := w^(2^h)
  have small : x+1 ∣ 2*n := by
    apply dvd_trans _ row
    rw [fk,pow_mul]
    simpa only [one_pow,x] using ko.nat_add_dvd_pow_add_pow x 1
  have inX : 65537 ∣ x+1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    simp only [x,Nat.cast_add,Nat.cast_pow,Nat.cast_one,first,neg_add_cancel]
  exact nosq (candidate_shift_forces_seed_square cand (by decide : 1<4) ha hm
    (by norm_num : Nat.Prime 65537) (by decide) (dvd_refl 65537) res small inX)

/-- All five repeated bases in the upstream fixed-seed child supply zero,
for every exponent whose shifted row occurs in the candidate. -/
theorem layer_four_no_w_supply {n m w f : ℕ} (cand : n ∈ candidates)
    (ha : padicValNat 2 n = 2^4*m) (hm : Odd m)
    (wlist : w ∈ ([20809,21031,22531,23011,24391] : List ℕ))
    (row : w^f+1 ∣ 2*n) : ¬65537 ∣ w^f+1 := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at wlist
  rcases wlist with rfl|rfl|rfl|rfl|rfl
  · exact no_repeated_row (h:=15) cand ha hm (by reduce_mod_char) (by decide +kernel) (by decide +kernel) row
  · exact no_repeated_row (h:=14) cand ha hm (by reduce_mod_char) (by decide +kernel) (by decide +kernel) row
  · exact no_repeated_row (h:=15) cand ha hm (by reduce_mod_char) (by decide +kernel) (by decide +kernel) row
  · exact no_repeated_row (h:=8) cand ha hm (by reduce_mod_char) (by decide +kernel) (by decide +kernel) row
  · exact no_repeated_row (h:=15) cand ha hm (by reduce_mod_char) (by decide +kernel) (by decide +kernel) row

private theorem no_3967_supply {f : ℕ} (odd : Odd f) : ¬65537 ∣ 3967^f+1 := by
  intro hit
  obtain ⟨k,_,eq⟩ := odd_multiple_of_hit
    (by reduce_mod_char : (3967 : ZMod 65537)^(2^15) = -1) (field_hit hit)
  obtain ⟨j,hj⟩ := odd
  omega

/-- The exact total from simple rows, with the repeated support and five-base
list named as in the upstream fixed-seed reduction. -/
theorem layer_four_simple_balance {n m w : ℕ} (cand : n ∈ candidates)
    (ha : padicValNat 2 n = 2^4*m) (hm : Odd m)
    (hs : ∀ q, q ∈ ({3967,w,65537} : Finset ℕ) ↔ q.Prime ∧ q≠2 ∧ q^2 ∣ n)
    (wlist : w ∈ ([20809,21031,22531,23011,24391] : List ℕ)) :
    (∑ p ∈ simple n, (p+1).factorization 65537) + 1 = n.factorization 65537 := by
  have perf := (candidate_data cand).1
  have zp : Nat.Prime 65537 := by norm_num
  have htwo : 2 ∈ n.primeFactors := by
    have pos : 0 < n.factorization 2 := by
      rw [Nat.factorization_def n Nat.prime_two,ha]
      exact Nat.mul_pos (by decide) hm.pos
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
      (Nat.prime_two.dvd_iff_one_le_factorization perf.2.ne').mpr pos,perf.2.ne'⟩
  have notSimple : 2 ∉ simple n := fun h => (mem_simple h).2.1 rfl
  have sub : insert 2 (simple n) ⊆ n.primeFactors := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl|h
    · exact htwo
    · exact (mem_simple h).1
  have oddR : Odd (n.factorization 3967) := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,o,_⟩ := cand
    exact o
  have simpleSum : (∑ p∈simple n,shiftWeight n 65537 p) =
      ∑ p∈simple n,(p+1).factorization 65537 := by
    apply Finset.sum_congr rfl
    intro p hp
    simp only [shiftWeight,(mem_simple hp).2.2,pow_one,Nat.add_comm 1 p]
  have binary : shiftWeight n 65537 2=1 := by
    rw [shiftWeight,Nat.factorization_def n Nat.prime_two,Nat.add_comm 1,
      Nat.factorization_def _ zp]
    exact (layer_four_binary_valuation cand ha hm).2
  have eq := Finset.sum_subset (f:=shiftWeight n 65537) sub (by
    intro p hp out
    have p2 : p≠2 := fun e => out (Finset.mem_insert.mpr (Or.inl e))
    have ps : p ∉ simple n := fun h => out (Finset.mem_insert_of_mem h)
    have pr := Nat.mem_primeFactors.mp hp
    have inside : p ∈ ({3967,w,65537} : Finset ℕ) := by
      by_contra notIn
      exact ps (simple_of_dvd perf.2.ne' hs pr.1 p2 pr.2.1 notIn)
    apply Nat.factorization_eq_zero_of_not_dvd
    rw [Nat.add_comm 1]
    simp only [Finset.mem_insert,Finset.mem_singleton] at inside
    rcases inside with rfl|rfl|rfl
    · exact no_3967_supply oddR
    · apply layer_four_no_w_supply cand ha hm wlist
      have full := Finset.dvd_prod_of_mem (fun q => 1+q^n.factorization q) hp
      rwa [perf.1,Nat.add_comm 1] at full
    · have nonzero : n.factorization 65537 ≠ 0 := (zp.factorization_pos_of_dvd perf.2.ne' pr.2.1).ne'
      have base := dvd_pow_self 65537 nonzero
      exact fun h => zp.not_dvd_one ((Nat.dvd_add_iff_right base).mpr h))
  rw [Finset.sum_insert notSimple,binary,simpleSum] at eq
  calc
    _ = 1 + ∑ p ∈ simple n, (p+1).factorization 65537 := Nat.add_comm _ _
    _ = ∑ p ∈ n.primeFactors,shiftWeight n 65537 p := eq
    _ = _ := Erdos1052SeedFactors.valuation_sum perf (by decide : 65537 ≠ 2)

theorem layer_four_simple_supply {n m w : ℕ} (cand : n ∈ candidates)
    (ha : padicValNat 2 n = 2^4*m) (hm : Odd m)
    (hs : ∀ q, q ∈ ({3967,w,65537} : Finset ℕ) ↔ q.Prime ∧ q≠2 ∧ q^2 ∣ n)
    (wlist : w ∈ ([20809,21031,22531,23011,24391] : List ℕ))
    (hz : 128 ∣ n.factorization 65537) :
    127 ≤ ∑ p ∈ simple n, (p+1).factorization 65537 := by
  have eq := layer_four_simple_balance cand ha hm hs wlist
  omega

/-- The fixed-seed balance forces supply outside the seed tree even when
the binary exponent has a nontrivial odd multiplier. -/
theorem layer_four_external_simple {n m w : ℕ} (cand : n ∈ candidates)
    (ha : padicValNat 2 n = 2^4*m) (hm : Odd m)
    (hs : ∀ q, q ∈ ({3967,w,65537} : Finset ℕ) ↔ q.Prime ∧ q≠2 ∧ q^2 ∣ n)
    (wlist : w ∈ ([20809,21031,22531,23011,24391] : List ℕ)) :
    ∃ p ∈ simple n, p ∉ inside n 65537 ∧ 65537 ∣ p+1 := by
  obtain ⟨perf,sevenIn,_,data⟩ := candidate_data cand
  obtain ⟨zp,z2,sq⟩ := (hs 65537).mp (by simp)
  obtain ⟨lo,hg,eg⟩ := data 65537 zp z2 sq (by decide)
  apply Erdos1052SeedActual.exists_simple_outside perf sevenIn lo zp (by decide) hg eg
  have bal := layer_four_simple_balance cand ha hm hs wlist
  simpa only [Erdos1052SeedActual.k, Nat.add_comm 1] using bal.ge

private def smallSupplyHits : List ℕ := [262147,1073758207,4159764463,4295032831]

private def smallSupplyCofactors : List ℕ :=
  [1,223,3967,16381,19423,20809,21031,22531,23011,24391]

private def hasSupplyFactor (q : ℕ) : Bool :=
  ([3,5,7,13,17,19,31,37,53,181,839,3079] : List ℕ).any
    (fun d => decide (1 < d ∧ d < q ∧ d ∣ q))

private theorem supplyFactor_sound {q : ℕ} (h : hasSupplyFactor q=true) : ¬q.Prime := by
  obtain ⟨d,_,hit⟩ := List.any_eq_true.mp h
  obtain ⟨lo,hi,dv⟩ := of_decide_eq_true hit
  exact Nat.not_prime_of_dvd_of_lt dv (by omega) hi

/-- Arithmetic tables used to count the supply through the fixed height
65537 squared. The support argument selecting these cofactors is in the note. -/
theorem fixed_supply_window_tables :
    ([1,223,607,3967,7933,8191,16381] : List ℕ).all (fun c =>
      (List.range 17).all fun b =>
        let q := 2^b*c-1
        decide (19423 < q → q ≤ 32768 → ¬q.Prime)) = true ∧
    smallSupplyCofactors.all (fun c => (List.range 17).all fun b =>
      let q := 65537*(2^b*c)-1
      decide (0 < b → q ≤ 65537^2 → q%3=1 → q ∉ smallSupplyHits → ¬q.Prime)) = true := by
  have certified :
      ([1,223,607,3967,7933,8191,16381] : List ℕ).all (fun c =>
        (List.range 17).all fun b =>
          let q := 2^b*c-1
          decide (19423 < q → q ≤ 32768 → hasSupplyFactor q=true)) = true ∧
      smallSupplyCofactors.all (fun c => (List.range 17).all fun b =>
        let q := 65537*(2^b*c)-1
        decide (0 < b → q ≤ 65537^2 → q%3=1 → q ∉ smallSupplyHits → hasSupplyFactor q=true)) = true :=
    by decide +kernel
  constructor
  · apply List.all_eq_true.mpr
    intro c hc
    apply List.all_eq_true.mpr
    intro b hb
    have cert := List.all_eq_true.mp (List.all_eq_true.mp certified.1 c hc) b hb
    exact decide_eq_true (fun lo hi => supplyFactor_sound (of_decide_eq_true cert lo hi))
  · apply List.all_eq_true.mpr
    intro c hc
    apply List.all_eq_true.mpr
    intro b hb
    have cert := List.all_eq_true.mp (List.all_eq_true.mp certified.2 c hc) b hb
    exact decide_eq_true (fun pos hi mod3 miss =>
      supplyFactor_sound (of_decide_eq_true cert pos hi mod3 miss))

#print axioms candidate_repeated_supplier_wieferich
#print axioms candidate_shift_forces_seed_square
#print axioms exists_stable_binary_seed
#print axioms candidate_binary_seed_valuation
#print axioms layer_four_binary_valuation
#print axioms layer_four_no_w_supply
#print axioms layer_four_simple_balance
#print axioms layer_four_external_simple
#print axioms fixed_supply_window_tables
#print axioms layer_four_simple_supply
end Erdos1052LayerCuts
