import H2SeedForest
import PairModThree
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
  layer : Nat.fermatNumber t ∣ 2*n
  seed : ℕ
  lower_seed : lower t ≤ seed
  exceptional : ∀ q, q.Prime → q ∣ 2*n → q ≠ 2 → q ≠ 5 → q % 3 = 2 → q = seed
  shift : ∀ p, p.Prime → p ∣ Nat.fermatNumber t → 44089 < p → p%3=1 →
    p+1 ∣ 2*n ∧ ¬5 ∣ p+1 ∧ ¬7 ∣ p+1 ∧ ¬31 ∣ p+1
  small : ∀ q, q.Prime → q ∣ 2*n → q < 152 →
    q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31

private theorem layer_support {n t m : ℕ} (cand : n ∈ candidates) (ht : 1 < t)
    (ha : padicValNat 2 n = 2^t*m) (odd : Odd m) : Nonempty (Support n t) := by
  obtain ⟨perf,sevenIn,_⟩ := candidate_data cand
  obtain ⟨_,_,S,hS,hadm,hcap,_,h3,h5,h7,h19,hN,h16,h64,h31,hsmall,h607,h223,_,h991,_,_,
    _,_,_,_,h31source,_,hx,hlo,hhi,hgap,_⟩ := cand
  obtain ⟨_,_,z,w,mem,eq,_,_,_,_,_,zm,wm,_⟩ := Erdos1052H2Finite.classified perf
    hS hadm hcap h3 h5 h7 h19 h31 h223 h607 hN h16 h64 hsmall h991 hx hlo hhi hgap h31source
  have to_n {q : ℕ} (qp : q.Prime) (q2 : q ≠ 2) (hd : q ∣ 2*n) : q ∣ n :=
    (qp.dvd_mul.mp hd).resolve_left (fun h => q2 ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp h))
  have exc (q : ℕ) (qp : q.Prime) (hd : q ∣ 2*n) (q2 : q ≠ 2) (q5 : q ≠ 5) (qm : q%3=2) :
      q=z := only_seed perf hS eq wm sevenIn qp (to_n qp q2 hd) q2 q5 qm
  have layer : Nat.fermatNumber t ∣ 2*n := by
    clear * - perf ha odd
    have hpos : 0 < padicValNat 2 n := by rw [ha]; exact Nat.mul_pos (by positivity) (Nat.pos_of_ne_zero (fun hm => (by decide : ¬Odd (0:ℕ)) (hm ▸ odd)))
    have fpos : 0 < n.factorization 2 := by rwa [Nat.factorization_def n Nat.prime_two]
    have htwo : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
      ⟨Nat.prime_two,(Nat.prime_two.dvd_iff_one_le_factorization perf.2.ne').mpr fpos,perf.2.ne'⟩
    have full := Finset.dvd_prod_of_mem (fun q => 1+q^n.factorization q) htwo
    rw [perf.1,Nat.factorization_def n Nat.prime_two,ha,Nat.add_comm] at full
    apply dvd_trans _ full
    simpa [Nat.fermatNumber,pow_mul] using odd.nat_add_dvd_pow_add_pow (2^(2^t)) 1
  obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le (show 2 ≤ t from ht)
  have shape : 2^(2^t) = 16^(2^i) := by clear * - hi; rw [hi,pow_add,pow_mul]; norm_num
  have f3 : Nat.fermatNumber t % 3 = 2 := by
    change Nat.fermatNumber t ≡ 2 [MOD 3]
    unfold Nat.fermatNumber; rw [shape]
    simpa using (((show 16 ≡ 1 [MOD 3] by decide).pow (2^i)).add_right 1)
  have f5 : Nat.fermatNumber t ≡ 2 [MOD 5] := by
    unfold Nat.fermatNumber; rw [shape]
    simpa using (((show 16 ≡ 1 [MOD 5] by decide).pow (2^i)).add_right 1)
  obtain ⟨r,rp,rd,rm⟩ := witness_prime f3
  have r2 : r≠2 := by clear * - ht rp rd; rintro rfl; have := factor_lower ht rp rd; unfold lower at this; have a : (2:ℕ)^2 ≤ 2^(t+2) := Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _); omega
  have r5 : r≠5 := by rintro rfl; exact (by decide : ¬5 ∣ 2) ((f5.dvd_iff (dvd_refl _)).mp rd)
  have rz := exc r rp (rd.trans layer) r2 r5 rm
  have wz : w ≤ 44089 := of_decide_eq_true (List.all_eq_true.mp
    (by decide : Erdos1052MixedCandidates.survivors.all (fun u => decide (u ≤ 44089)) = true) w mem)
  refine ⟨⟨layer,z,rz ▸ factor_lower ht rp rd,exc,?_,?_⟩⟩
  · intro p pp pd big pm
    have pout : p ∉ S := by rw [eq]; clear * - big pm zm wz; simp only [Finset.mem_insert,Finset.mem_singleton]; omega
    have p2 : p ≠ 2 := by clear * - big; omega
    have ps := simple_of_dvd perf.2.ne' hS pp p2 (to_n pp p2 (pd.trans layer)) pout
    have outside : p ∉ seven := by clear * - big; simp [seven]; omega
    have sat := saturated perf sevenIn (by
      have sq := ((hS 3967).mp hx).2.2
      have := ((by norm_num : Nat.Prime 3967).pow_dvd_iff_le_factorization perf.2.ne').mp sq
      clear * - this
      omega) h31source ps outside
    have full := Finset.dvd_prod_of_mem (fun q => 1+q^n.factorization q) (mem_simple ps).1
    rw [perf.1,(mem_simple ps).2.2,pow_one,Nat.add_comm] at full
    exact ⟨full,sat.2.1,sat.2.2.1,sat.2.2.2.2⟩
  · intro q qp qd qsmall
    by_cases q2 : q=2
    · exact Or.inl q2
    · exact hsmall q qp (to_n qp q2 qd) qsmall


/-- Below the square of the Fermat prime-factor lower bound, an odd divisor of
2n coprime to five and equal to one modulo three has every divisor one modulo three. -/
theorem divisors_one_below_square {n t m u : ℕ} (cand : n ∈ candidates) (ht : 1 < t)
    (ha : padicValNat 2 n = 2^t*m) (odd : Odd m) (un : u ∣ 2*n)
    (uodd : ¬2 ∣ u) (u5 : ¬5 ∣ u) (u3 : u%3=1) (cap : u < (2^(t+2)+1)^2) :
    ∀ d, d ∣ u → d%3=1 := by
  obtain ⟨s⟩ := layer_support cand ht ha odd
  have forces (d : ℕ) (dv : d ∣ u) (dm : d%3=2) : s.seed ∣ d := by
    obtain ⟨q,qp,qd,qm⟩ := witness_prime dm
    have qu := qd.trans dv
    have q2 : q≠2 := fun eq => uodd (eq ▸ qu)
    have q5 : q≠5 := fun eq => u5 (eq ▸ qu)
    have qn := qu.trans un
    exact s.exceptional q qp qn q2 q5 qm ▸ qd
  intro d dv
  obtain ⟨e,he⟩ := dv
  have eqm : (d%3)*(e%3)%3 = 1 := by rw [← Nat.mul_mod, ← he, u3]
  have dm := Nat.mod_lt d (by decide : 0<3)
  have em := Nat.mod_lt e (by decide : 0<3)
  by_contra h
  have split : d%3=2 ∧ e%3=2 := by
    rcases (show d%3=0 ∨ d%3=2 by omega) with x|x
    · simp [x] at eqm
    · refine ⟨x,?_⟩
      rcases (show e%3=0 ∨ e%3=1 ∨ e%3=2 by omega) with y|y|y <;> simp_all
  have zd := forces d ⟨e,he⟩ split.1
  have ze := forces e (he ▸ dvd_mul_left e d) split.2
  have zz : s.seed^2 ∣ u := by rw [he,pow_two]; exact Nat.mul_dvd_mul zd ze
  have up : s.seed^2 ≤ u := Nat.le_of_dvd (by omega) zz
  exact cap.not_ge ((Nat.pow_le_pow_left s.lower_seed 2).trans up)

/-- In a small simple factor's odd half, even a composite divisor cannot be two modulo three. -/
theorem half_divisors_one {n t m p : ℕ} (cand : n ∈ candidates) (ht : 1 < t)
    (ha : padicValNat 2 n = 2^t*m) (odd : Odd m) (big : 44089 < p) (pm : p%3=1)
    (pd : p ∣ Nat.fermatNumber t) (cap : p < (2^(t+2)+1)^2) :
    ∀ d, d ∣ (p+1)/2 → d%3=1 := by
  obtain ⟨s⟩ := layer_support cand ht ha odd
  have pp := small_divisor_prime ht (show 1 < p by omega) cap pd
  have shift := s.shift p pp pd big pm
  obtain ⟨k,hk⟩ := Nat.fermat_primeFactors_one_lt t p ht pp pd
  have pow4 : 4 ∣ 2^(t+2) := by rw [pow_add]; exact dvd_mul_left _ _
  have hm4 : p%4=1 := by
    obtain ⟨j,hj⟩ := pow4
    have h : p = 4*(k*j)+1 := by rw [hk,hj]; ring
    omega
  let u := (p+1)/2
  have hn : p+1=2*u := by dsimp [u]; omega
  have uodd : ¬2 ∣ u := by dsimp [u]; omega
  have u3 : u%3=1 := by omega
  have u5 : ¬5 ∣ u := fun h => shift.2.1 (h.trans (hn ▸ dvd_mul_left u 2))
  apply divisors_one_below_square cand ht ha odd _ uodd u5 u3
  · apply lt_of_le_of_lt _ cap
    dsimp [u]; omega
  · exact (show u ∣ p+1 from hn ▸ dvd_mul_left u 2).trans shift.1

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
  have all_one := half_divisors_one cand ht ha odd big pm pd cap x.divisor dv
  obtain ⟨s⟩ := layer_support cand ht ha odd
  have shift := s.shift _ (small_divisor_prime ht (by omega) cap pd) pd big pm
  have par : x.factor+1=2*((x.factor+1)/2) := by omega
  have dr : x.divisor ∣ x.factor+1 := calc
    x.divisor ∣ (x.factor+1)/2 := dv
    _ ∣ 2*((x.factor+1)/2) := dvd_mul_left _ _
    _ = x.factor+1 := par.symm
  rcases reason with bad|seven|thirtyOne|⟨rp,lo,hi,other,other'⟩
  · omega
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

/-- Every fixed odd modulus gives the same binary-row residue as at the smallest
exponent in this layer on a whole progression of odd multipliers. -/
theorem binary_residue_progression {M : ℕ} (cop : Nat.Coprime 2 M) (t j : ℕ) :
    2^(2^t*(1+2*j*Nat.totient M))+1 ≡ Nat.fermatNumber t [MOD M] := by
  have step := (Nat.ModEq.pow_totient cop).pow (2^t*(2*j))
  rw [← pow_mul,one_pow] at step
  have ex : 2^t*(1+2*j*Nat.totient M) = 2^t + Nat.totient M*(2^t*(2*j)) := by ring
  rw [ex,pow_add,Nat.fermatNumber]
  simpa using ((Nat.ModEq.refl (2^(2^t))).mul step).add_right 1

#print axioms h2_iff_remaining_layers
#print axioms divisors_one_below_square
#print axioms binary_residue_progression
#print axioms half_divisors_one
#print axioms candidate_excludes_layer
end Erdos1052LayerCuts
