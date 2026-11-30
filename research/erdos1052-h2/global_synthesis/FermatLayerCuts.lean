import H2SeedForest
import PairModThree
import Mathlib.NumberTheory.Multiplicity
import Mathlib.NumberTheory.Fermat

/-! Fermat-layer exclusions for the full H2 candidate set. -/
namespace Erdos1052LayerCuts
open Erdos1052H2Supply Erdos1052H2Supply.Support Erdos1052H2PairModThree
open Erdos1052H2Audit Erdos1052H2SeedForest

set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
set_option exponentiation.threshold 1024

private def lower (t : ℕ) := 2^(t+2)+1

private theorem factor_lower {t p : ℕ} (ht : 1 < t) (hp : p.Prime)
    (hd : p ∣ Nat.fermatNumber t) : lower t ≤ p := by
  obtain ⟨k,hk⟩ := Nat.fermat_primeFactors_one_lt t p ht hp hd
  cases k with
  | zero => simp at hk; have := hp.two_le; omega
  | succ k => unfold lower; rw [hk,Nat.succ_mul]; omega

/-- A sufficiently small nontrivial divisor of a Fermat layer proves its own primality. -/
theorem small_divisor_prime {t d : ℕ} (ht : 1 < t) (hd : 1 < d)
    (bound : d < (2^(t+2)+1)^2) (dvd : d ∣ Nat.fermatNumber t) : d.Prime := by
  by_contra bad
  have lo := factor_lower ht (Nat.minFac_prime (by omega : d ≠ 1)) ((Nat.minFac_dvd d).trans dvd)
  have le := (Nat.pow_le_pow_left lo 2).trans (Nat.minFac_sq_le_self (by omega) bad)
  exact (Nat.not_le_of_lt bound) le

private structure Support (n t : ℕ) where
  binary : 2^(padicValNat 2 n)+1 ∣ 2*n
  layer : Nat.fermatNumber t ∣ 2*n
  seed : ℕ
  lower_seed : lower t ≤ seed
  seed_mod : seed % 3 = 2
  exceptional : ∀ q, q.Prime → q ∣ 2*n → q ≠ 2 → q ≠ 5 → q % 3 = 2 → q = seed
  shift : ∀ p, p.Prime → p ∣ Nat.fermatNumber t → 44089 < p → p%3=1 →
    p+1 ∣ 2*n ∧ ¬5 ∣ p+1 ∧ ¬7 ∣ p+1 ∧ ¬31 ∣ p+1
  small : ∀ q, q.Prime → q ∣ 2*n → q < 152 →
    q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31

private theorem layer_support {n t m : ℕ} (cand : n ∈ candidates) (ht : 1 < t)
    (ha : padicValNat 2 n = 2^t*m) (odd : Odd m) : Nonempty (Support n t) := by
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
  have big : 5 < r := by
    clear * - ht lr
    have h : 2^3 ≤ (2:ℕ)^(t+2) := Nat.pow_le_pow_right (by decide) (by omega)
    clear * - h lr
    unfold lower at lr
    omega
  have rz := exc r rp (rd.trans layer) (by clear * - big; omega) (by clear * - big; omega) rm
  have wz : w ≤ 44089 := of_decide_eq_true (List.all_eq_true.mp
    (by decide : Erdos1052MixedCandidates.survivors.all (fun u => decide (u ≤ 44089)) = true) w mem)
  refine ⟨⟨binary,layer,z,rz ▸ lr,zm,exc,?_,?_⟩⟩
  · intro p pp pd big pm
    have pout : p ∉ S := by rw [eq]; clear * - big pm zm wz; simp only [Finset.mem_insert,Finset.mem_singleton]; omega
    have p2 : p ≠ 2 := by clear * - big; omega
    have ps := simple_of_dvd perf.2.ne' hS pp p2 (to_n pp p2 (pd.trans layer)) pout
    have outside : p ∉ seven := by clear * - big; simp [seven]; omega
    have sat := saturated perf sevenIn (by clear * - h3e; omega) h31source ps outside
    exact ⟨Erdos1052SeedFactors.simple_shift_dvd perf ps,sat.2.1,sat.2.2.1,sat.2.2.2.2⟩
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
  obtain ⟨s⟩ := layer_support cand ht ha hm
  have lo := factor_lower ht zp zd
  have big : 5 < z := by
    have h : 2^3 ≤ (2:ℕ)^(t+2) := Nat.pow_le_pow_right (by decide) (by omega)
    unfold lower at lo
    omega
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

private theorem no_repeated_row {n w h f : ℕ} (s : Support n 4) (ident : s.seed=65537)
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
    push_cast
    change (w : ZMod 65537)^(2^h)+1=0
    rw [first]; simp
  let D := (x+1)/2
  change x%60=1 at res
  have split : x+1=2*D := by dsimp [D]; omega
  have sub : D ∣ x+1 := split ▸ dvd_mul_left D 2
  have hv : 65537 ∣ D := by
    rw [split] at inX
    exact ((show Nat.Prime 65537 by norm_num).dvd_mul.mp inX).resolve_left (by decide)
  have D3 : D%3=1 := by dsimp [D]; omega
  have D2 : ¬2 ∣ D := by dsimp [D]; omega
  have D5 : ¬5 ∣ D := by dsimp [D]; omega
  have all := (all_divisors_one_iff_not_sq_dvd D3 (by decide : 65537%3=2)
    (fun q qp qD q3 => (s.exceptional q qp (qD.trans (sub.trans small))
      (fun e => D2 (e ▸ qD)) (fun e => D5 (e ▸ qD)) q3).trans ident)).2
      (fun sq => nosq (sq.trans sub))
  exact (by decide : ¬65537%3=1) (all 65537 hv)

/-- All five repeated bases in the upstream fixed-seed child supply zero,
for every exponent whose shifted row occurs in the candidate. -/
theorem layer_four_no_w_supply {n m w f : ℕ} (cand : n ∈ candidates)
    (ha : padicValNat 2 n = 2^4*m) (hm : Odd m)
    (wlist : w ∈ ([20809,21031,22531,23011,24391] : List ℕ))
    (row : w^f+1 ∣ 2*n) : ¬65537 ∣ w^f+1 := by
  obtain ⟨s⟩ := layer_support cand (by decide : 1<4) ha hm
  have ident : s.seed=65537 := (s.exceptional 65537 (by norm_num)
    ((dvd_refl 65537 : 65537 ∣ Nat.fermatNumber 4).trans s.layer)
    (by decide) (by decide) (by decide)).symm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at wlist
  rcases wlist with rfl|rfl|rfl|rfl|rfl
  · exact no_repeated_row (h:=15) s ident (by reduce_mod_char <;> decide) (by decide +kernel) (by decide +kernel) row
  · exact no_repeated_row (h:=14) s ident (by reduce_mod_char <;> decide) (by decide +kernel) (by decide +kernel) row
  · exact no_repeated_row (h:=15) s ident (by reduce_mod_char <;> decide) (by decide +kernel) (by decide +kernel) row
  · exact no_repeated_row (h:=8) s ident (by reduce_mod_char <;> decide) (by decide +kernel) (by decide +kernel) row
  · exact no_repeated_row (h:=15) s ident (by reduce_mod_char <;> decide) (by decide +kernel) (by decide +kernel) row

private theorem no_3967_supply {f : ℕ} (odd : Odd f) : ¬65537 ∣ 3967^f+1 := by
  intro hit
  obtain ⟨k,_,eq⟩ := odd_multiple_of_hit
    (by reduce_mod_char <;> decide : (3967 : ZMod 65537)^(2^15) = -1) (field_hit hit)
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
    change ¬65537 ∣ 1+p^n.factorization p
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

private theorem Support.divisors_one {n t u : ℕ} (s : Support n t) (un : u ∣ 2*n)
    (uodd : ¬2 ∣ u) (u5 : ¬5 ∣ u) (u3 : u%3=1) (cap : u < (2^(t+2)+1)^2) :
    ∀ d, d ∣ u → d%3=1 := by
  apply (all_divisors_one_iff_not_sq_dvd u3 s.seed_mod (fun q qp qu =>
    s.exceptional q qp (qu.trans un) (fun e => uodd (e ▸ qu)) (fun e => u5 (e ▸ qu)))).2
  intro sq
  exact cap.not_ge ((Nat.pow_le_pow_left s.lower_seed 2).trans (Nat.le_of_dvd (by omega) sq))

/-- Below the square of the Fermat prime-factor lower bound, an odd divisor of
2n coprime to five and equal to one modulo three has every divisor one modulo three. -/
theorem divisors_one_below_square {n t m u : ℕ} (cand : n ∈ candidates) (ht : 1 < t)
    (ha : padicValNat 2 n = 2^t*m) (odd : Odd m) (un : u ∣ 2*n)
    (uodd : ¬2 ∣ u) (u5 : ¬5 ∣ u) (u3 : u%3=1) (cap : u < (2^(t+2)+1)^2) :
    ∀ d, d ∣ u → d%3=1 := by
  obtain ⟨s⟩ := layer_support cand ht ha odd
  exact s.divisors_one un uodd u5 u3 cap

private theorem Support.half_one {n t p : ℕ} (s : Support n t) (ht : 1 < t)
    (pp : p.Prime) (pm : p%3=1) (pd : p ∣ Nat.fermatNumber t)
    (cap : p < (2^(t+2)+1)^2) (pn : p+1 ∣ 2*n) (p5 : ¬5 ∣ p+1) :
    ∀ d, d ∣ (p+1)/2 → d%3=1 := by
  obtain ⟨k,hk⟩ := Nat.fermat_primeFactors_one_lt t p ht pp pd
  have pow4 : 4 ∣ 2^(t+2) := by rw [pow_add]; exact dvd_mul_left _ _
  have hm4 : p%4=1 := by
    obtain ⟨j,hj⟩ := pow4
    have h : p = 4*(k*j)+1 := by rw [hk,hj]; ring
    omega
  have half : (p+1)/2 ∣ p+1 :=
    ⟨2, by omega⟩
  exact s.divisors_one (half.trans pn) (by omega) (fun h => p5 (h.trans half))
    (by omega) (by omega)

/-- In a small simple factor's odd half, even a composite divisor cannot be two modulo three. -/
theorem half_divisors_one {n t m p : ℕ} (cand : n ∈ candidates) (ht : 1 < t)
    (ha : padicValNat 2 n = 2^t*m) (odd : Odd m) (big : 44089 < p) (pm : p%3=1)
    (pd : p ∣ Nat.fermatNumber t) (cap : p < (2^(t+2)+1)^2) :
    ∀ d, d ∣ (p+1)/2 → d%3=1 := by
  obtain ⟨s⟩ := layer_support cand ht ha odd
  have pp := small_divisor_prime ht (show 1 < p by omega) cap pd
  have shift := s.shift p pp pd big pm
  exact s.half_one ht pp pm pd cap shift.1 shift.2.1

/-- Residue of 2^(2^t). The intermediate integers are bounded by the square of the modulus. -/
private def squareResidue (p : ℕ) : ℕ → ℕ
  | 0 => 2 % p
  | t+1 => (squareResidue p t)^2 % p

private theorem residue_eq (p t : ℕ) : squareResidue p t = 2^(2^t) % p := by
  induction t with
  | zero => simp [squareResidue]
  | succ t ih =>
    rw [squareResidue,ih,pow_succ (2:ℕ) t,pow_mul]
    exact Nat.pow_mod _ _ _ |>.symm

private theorem divides_layer {p t : ℕ} (test : squareResidue p t+1=p) : p ∣ Nat.fermatNumber t := by
  apply Nat.dvd_of_mod_eq_zero
  unfold Nat.fermatNumber
  rw [Nat.add_mod, ← residue_eq, Nat.add_mod_mod, test, Nat.mod_self]

private structure Row where
  t : ℕ
  k : ℕ
  b : ℕ
  divisor : ℕ

private def Row.factor (x : Row) := x.k*2^x.b+1

private def stop (r : ℕ) : Prop := r%3=2 ∨ r=7 ∨ r=31 ∨
  (r.Prime ∧ 7 < r ∧ r < 152 ∧ r≠19 ∧ r≠31)

private instance (r : ℕ) : Decidable (stop r) := by unfold stop; infer_instance

private def checked (x : Row) := decide (1 < x.t ∧ 44089 < x.factor ∧
  x.factor < (2^(x.t+2)+1)^2 ∧ squareResidue x.factor x.t+1 = x.factor ∧
  x.factor%3=1 ∧ x.factor%2=1 ∧ x.divisor ∣ (x.factor+1)/2 ∧ stop x.divisor)

private theorem reject_row {n m : ℕ} (x : Row) (cand : n ∈ candidates)
    (ha : padicValNat 2 n = 2^x.t*m) (odd : Odd m) (ok : checked x = true) : False := by
  obtain ⟨ht,big,cap,res,pm,podd,dv,reason⟩ := of_decide_eq_true ok
  have pd := divides_layer res
  obtain ⟨s⟩ := layer_support cand ht ha odd
  have pp := small_divisor_prime ht (show 1 < x.factor by omega) cap pd
  have shift := s.shift _ pp pd big pm
  have par : x.factor+1=2*((x.factor+1)/2) := by omega
  have dr : x.divisor ∣ x.factor+1 := calc
    x.divisor ∣ (x.factor+1)/2 := dv
    _ ∣ 2*((x.factor+1)/2) := dvd_mul_left _ _
    _ = x.factor+1 := par.symm
  rcases reason with bad|seven|thirtyOne|⟨rp,lo,hi,other,other'⟩
  · have := s.half_one ht pp pm pd cap shift.1 shift.2.1 x.divisor dv
    omega
  · exact shift.2.2.1 (seven ▸ dr)
  · exact shift.2.2.2 (thirtyOne ▸ dr)
  · have := s.small _ rp (dr.trans shift.1) hi
    omega

private def rows : List Row := [
  ⟨52,81909357657279,54,7⟩,
  ⟨63,9,67,73⟩,
  ⟨64,17853639,67,7⟩,
  ⟨66,7551,69,7⟩,
  ⟨72,76432329,74,129803⟩,
  ⟨86,20018578522347,88,7⟩,
  ⟨90,198922467387,92,13⟩,
  ⟨96,3334131633063,101,127⟩,
  ⟨99,16233,104,5⟩,
  ⟨118,1527888802614951,120,1527893⟩,
  ⟨122,5234775,124,197⟩,
  ⟨132,1075441212722595,135,7⟩,
  ⟨142,8152599,145,5⟩,
  ⟨146,37092477,148,73⟩,
  ⟨150,5439,154,13⟩,
  ⟨164,1835601567,167,17⟩,
  ⟨166,2674670937447,171,7⟩,
  ⟨195,48595346636925,197,17⟩,
  ⟨201,4845,204,683⟩,
  ⟨205,232905,207,89⟩,
  ⟨207,3,209,7⟩,
  ⟨226,15,229,23⟩,
  ⟨251,322072887044529,253,5⟩,
  ⟨256,36986355,258,151⟩,
  ⟨267,177,271,2499443⟩,
  ⟨268,21,276,61⟩,
  ⟨274,58130105122923,277,359⟩,
  ⟨275,22347,279,31⟩,
  ⟨286,78472588395,288,7⟩,
  ⟨287,8662575142599,289,5⟩,
  ⟨299,272392805475,304,139⟩,
  ⟨334,27609,341,5⟩,
  ⟨375,733251,377,401⟩,
  ⟨416,8619,418,43649⟩,
  ⟨417,118086729,421,5⟩,
  ⟨425,44893411020831,427,5⟩,
  ⟨431,5769285,434,977⟩,
  ⟨517,84977118993,520,5⟩,
  ⟨544,225,547,17⟩,
  ⟨569,6616590375,575,7⟩,
  ⟨667,491628159,669,5⟩,
  ⟨692,717,695,7⟩]

private theorem all_checked : rows.all checked = true := by decide +kernel

private theorem reject_pair {n t m p q : ℕ} (cand : n ∈ candidates) (ht : 1 < t)
    (ha : padicValNat 2 n = 2^t*m) (odd : Odd m)
    (hp : 5 < p ∧ p < (2^(t+2)+1)^2 ∧ p%3=2 ∧ squareResidue p t+1=p)
    (hq : 5 < q ∧ q < (2^(t+2)+1)^2 ∧ q%3=2 ∧ squareResidue q t+1=q)
    (ne : p ≠ q) : False := by
  obtain ⟨s⟩ := layer_support cand ht ha odd
  have seed (v : ℕ) (vbig : 5 < v) (vc : v < (2^(t+2)+1)^2) (vm : v%3=2)
      (vr : squareResidue v t+1=v) : v=s.seed := by
    have vd := divides_layer vr
    exact s.exceptional v (small_divisor_prime ht (by omega) vc vd) (vd.trans s.layer)
      (by omega) (by omega) vm
  exact ne ((seed p hp.1 hp.2.1 hp.2.2.1 hp.2.2.2).trans
    (seed q hq.1 hq.2.1 hq.2.2.1 hq.2.2.2).symm)

/-- Binary valuations whose entire odd-multiple families are excluded. -/
def excluded : List ℕ := rows.map Row.t ++ [77,284]

/-- No H2 candidate has binary exponent 2^t times any odd integer for any listed t. -/
theorem candidate_excludes_layer {n t m : ℕ} (cand : n ∈ candidates) (odd : Odd m)
    (ha : padicValNat 2 n = 2^t*m) : t ∉ excluded := by
  intro hit
  rcases List.mem_append.mp hit with row|pair
  · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp row
    exact reject_row x cand ha odd (List.all_eq_true.mp all_checked x hx)
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at pair
    rcases pair with rfl|rfl
    · exact reject_pair (p:=425*2^79+1) (q:=5940341195*2^79+1)
        cand (by decide) ha odd (by decide +kernel) (by decide +kernel) (by decide)
    · exact reject_pair (p:=7*2^290+1) (q:=1061341513*2^286+1)
        cand (by decide) ha odd (by decide +kernel) (by decide +kernel) (by decide)

theorem excluded_count : excluded.length = 44 ∧ excluded.Nodup := by decide +kernel

/-- The remaining bound is equivalent to the literal H2 proposition of PR 55857. -/
theorem h2_iff_remaining_layers :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H1_R1.H2 ↔
    ∃ A : ℕ, ∀ n ∈ candidates, ∀ t m : ℕ, Odd m →
      padicValNat 2 n = 2^t*m → t ∉ excluded → 2^t*m ≤ A := by
  rw [exact_family]
  constructor
  · rintro ⟨A, bound⟩
    exact ⟨A, fun n cand _ _ _ ha _ => ha ▸ bound n cand⟩
  · rintro ⟨A, bound⟩
    refine ⟨A,fun n cand => ?_⟩
    by_cases zero : padicValNat 2 n = 0
    · simpa only [zero] using Nat.zero_le A
    · obtain ⟨t,m,odd,ha⟩ := Nat.exists_eq_two_pow_mul_odd zero
      rw [ha]
      exact bound n cand t m odd ha (candidate_excludes_layer cand odd ha)

/-- An odd multiplier realized by an actual candidate in binary layer t. -/
def layerOccurs (t m : ℕ) : Prop :=
  Odd m ∧ ∃ n ∈ candidates, padicValNat 2 n = 2^t*m

/-- The bounds on the odd multipliers may depend on the layer. Only the set of
realized indices needs a common bound for these local estimates to imply H2. -/
theorem h2_iff_bounded_layers :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H1_R1.H2 ↔
    (∃ T : ℕ, ∀ t m, layerOccurs t m → t ≤ T) ∧
    (∀ t, ∃ M : ℕ, ∀ m, layerOccurs t m → m ≤ M) := by
  constructor
  · intro h2
    obtain ⟨A,hA⟩ := exact_family.mp h2
    have bound {t m : ℕ} (h : layerOccurs t m) : 2^t*m ≤ A := by
      obtain ⟨_,n,hn,ha⟩ := h
      exact ha ▸ hA n hn
    constructor
    · refine ⟨A,fun t m h => ?_⟩
      have hm : 0 < m := h.1.pos
      exact (Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_right _ hm)).trans (bound h)
    · exact fun t => ⟨A,fun m h => (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2^t)).trans (bound h)⟩
  · rintro ⟨⟨T,ht⟩,localBounds⟩
    choose M hM using localBounds
    apply h2_iff_remaining_layers.mpr
    refine ⟨(Finset.range (T+1)).sup (fun t => 2^t*M t), ?_⟩
    intro n hn t m odd ha _
    have h : layerOccurs t m := ⟨odd,n,hn,ha⟩
    exact (Nat.mul_le_mul_left _ (hM t m h)).trans
      (Finset.le_sup (f := fun t => 2^t*M t) (Finset.mem_range_succ_iff.mpr (ht t m h)))

/-- Every fixed odd modulus gives the same binary-row residue as at the smallest
exponent in this layer on a whole progression of odd multipliers. -/
theorem binary_residue_progression {M : ℕ} (cop : Nat.Coprime 2 M) (t j : ℕ) :
    2^(2^t*(1+2*j*Nat.totient M))+1 ≡ Nat.fermatNumber t [MOD M] := by
  have step := (Nat.ModEq.pow_totient cop).pow (2^t*(2*j))
  rw [← pow_mul,one_pow] at step
  have ex : 2^t*(1+2*j*Nat.totient M) = 2^t + Nat.totient M*(2^t*(2*j)) := by ring
  rw [ex,pow_add,Nat.fermatNumber]
  simpa using ((Nat.ModEq.refl (2^(2^t))).mul step).add_right 1

#print axioms candidate_binary_seed_valuation
#print axioms layer_four_binary_valuation
#print axioms layer_four_no_w_supply
#print axioms layer_four_simple_balance
#print axioms layer_four_simple_supply
#print axioms h2_iff_bounded_layers
#print axioms h2_iff_remaining_layers
#print axioms all_divisors_one_iff_not_sq_dvd
#print axioms excluded_count
#print axioms divisors_one_below_square
#print axioms binary_residue_progression
#print axioms half_divisors_one
#print axioms candidate_excludes_layer
end Erdos1052LayerCuts
