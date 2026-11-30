import H2FermatSeedValuation
import H2ExponentCertificates

/-! Divisor obstructions for the odd multiplier of a binary exponent. -/
namespace Erdos1052LayerCuts
open Erdos1052H2Audit Erdos1052H2PairModThree Erdos1052H2ExponentCert
open Erdos1052H2Supply Erdos1052H2Supply.Support Erdos1052H2SeedForest

/-- Each odd divisor of a multiplier contributes its complete binary shift. -/
theorem divisor_binary_dvd {b m d : ℕ} (hm : Odd m) (dm : d ∣ m) :
    2^(b*d)+1 ∣ 2^(b*m)+1 := by
  obtain ⟨k,hk⟩ := dm
  have ko : Odd k := by
    apply Nat.odd_iff.mpr
    by_contra bad
    have ek : 2 ∣ k := by omega
    have em : 2 ∣ m := hk ▸ dvd_mul_of_dvd_right ek d
    obtain ⟨j,hj⟩ := hm
    omega
  rw [hk,←Nat.mul_assoc,pow_mul 2 (b*d) k]
  simpa using ko.nat_add_dvd_pow_add_pow (2^(b*d)) 1

theorem LayerSupport.divisor_row {n t m d : ℕ} (s : LayerSupport n t)
    (ha : padicValNat 2 n = 2^t*m) (hm : Odd m) (dm : d ∣ m) :
    2^(2^t*d)+1 ∣ 2*n := by
  apply dvd_trans _ s.binary
  rw [ha]
  exact divisor_binary_dvd hm dm

/-- One factor two modulo three, coprime to 10 and the Fermat layer, excludes
every multiple of its index. The witness need not be prime. -/
theorem forbidden_multiplier {n t m d q : ℕ} (s : LayerSupport n t)
    (ha : padicValNat 2 n = 2^t*m) (hm : Odd m)
    (row : q ∣ 2^(2^t*d)+1) (res : q%3=2) (two : ¬2 ∣ q) (five : ¬5 ∣ q)
    (cop : q.Coprime (Nat.fermatNumber t)) : ¬d ∣ m := by
  intro dm
  obtain ⟨r,rp,rd,rm⟩ := witness_prime res
  have eq := s.exceptional r rp (rd.trans (row.trans (s.divisor_row ha hm dm)))
    (fun h => two (h ▸ rd)) (fun h => five (h ▸ rd)) rm
  exact rp.not_dvd_one (cop.gcd_eq_one ▸ Nat.dvd_gcd rd (eq ▸ s.seed_dvd))

/-- The product of a forest with only dyadic terminal factors cannot lie
between one and 2 / (32 / 31) if its denominator is just above a power of two. -/
theorem component_spends_odd {N A L C : ℕ} (above : 2^A < N)
    (near : 31*N < 32*2^A) (gain : N < 2^L*C)
    (cap : 32*(2^L*C) ≤ 62*N) : C ≠ 1 := by
  rintro rfl
  simp only [Nat.mul_one] at gain cap
  have al : A<L := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0<2) h
    omega
  have step := Nat.pow_le_pow_right (by decide : 0<2) (show A+1≤L by omega)
  rw [pow_succ] at step
  omega

/-- A multiplier coprime to the prime-field group order cannot conceal
a nontrivial residue in the leaf congruence. -/
theorem leaf_base_modEq {B s p : ℕ} (pp : p.Prime) (positive : 0<s)
    (cop : s.Coprime (p-1)) (hit : B^s ≡ 1 [MOD p]) : B ≡ 1 [MOD p] := by
  let : Fact p.Prime := ⟨pp⟩
  let x : ZMod p := B
  have root : x^s=1 := by
    simpa only [x,Nat.cast_pow,Nat.cast_one] using
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr hit
  have nz : x≠0 := by
    intro eq
    simpa [eq,positive.ne'] using root
  have div := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one root)
    (orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nz))
  rw [cop.gcd_eq_one] at div
  have eq := pow_orderOf_eq_one x
  rw [Nat.eq_one_of_dvd_one div,pow_one] at eq
  exact (ZMod.natCast_eq_natCast_iff B 1 p).mp (by simpa only [x,Nat.cast_one] using eq)

/-- In the layer-four leaf estimate with s = 1 mod 5, each of the first
three even multiples of the required leaf, less one, has a proper divisor. -/
theorem layer_four_leaf_successors (s : ℕ) (res : s%5=1) :
    11 ∣ 4*65536^s-3 ∧ 3 ∣ 8*65536^s-5 ∧ 5 ∣ 12*65536^s-7 := by
  let x := 65536^s
  change 11 ∣ 4*x-3 ∧ 3 ∣ 8*x-5 ∧ 5 ∣ 12*x-7
  have eleven : x ≡ 9 [MOD 11] := by
    have hs : s=5*(s/5)+1 := by omega
    have step : (65536:ℕ)^5 ≡ 1 [MOD 11] := by decide
    have last : 65536 ≡ 9 [MOD 11] := by decide
    calc
      x = ((65536:ℕ)^5)^(s/5)*65536 := by
        dsimp only [x]
        conv_lhs => rw [hs,pow_succ,pow_mul]
      _ ≡ 9 [MOD 11] := by simpa only [one_pow,one_mul] using (step.pow (s/5)).mul last
  have fifteen : x ≡ 1 [MOD 15] := by
    simpa only [x,one_pow] using (show 65536 ≡ 1 [MOD 15] by decide).pow s
  change x%11=9 at eleven
  change x%15=1 at fifteen
  have a := Nat.mod_add_div x 11
  have b := Nat.mod_add_div x 15
  exact ⟨⟨4*(x/11)+3,by omega⟩,⟨40*(x/15)+1,by omega⟩,⟨36*(x/15)+1,by omega⟩⟩

/-- Exact comparisons for the ordinary and seed-bearing leaf paths in the
fixed layer. The possible 8191 path also contains its unique owner 16381. -/
theorem fixed_layer_leaf_caps :
    (181 ∣ (2*16381-1 : ℕ) ∧ 3 ∣ (4*16381-1 : ℕ) ∧ 5 ∣ (6*16381-1 : ℕ)) ∧
    (let B : ℚ := 65536
     let z := B+1
     let U := 1/(2*B-1)+2/(16*B-10)+4/(3*(4*B-1))
     let S := 4/(3*(2*z-1))+2/((1-1/z^2)*z*(z-1))
     let T : ℚ := 1/8191+1/16381+2/(8*16381-2)
     U+S < 2/z-1/B^2 ∧ U+S+T < 15/z-1/B^2 ∧ 12/B < 1/8192+1/16382) := by
  decide +kernel

/-- Upper support in a seed-only squarefree component when its abundance
excludes the small leaves. Nonmembers in the height window have checked factors. -/
def seedOnlyPrefix : List ℕ :=
  [8191,16381,131071,262147,524287,1048573,4194271,16777183,33548287,33554167,67108351]

def seedOnlyLeaves : List ℕ := [8191,131071,262147,524287]

private def prefixFactors : List ℕ := [5,7,11,13,17,19,31,47,53,71,181,233,397,2017,3079]

private def nextLabel (c : ℕ) := if c=1 ∨ c=65537 then seedOnlyLeaves else seedOnlyPrefix

private def prefixTest (c u : ℕ) :=
  let p := 2^u*c-1
  decide (0<u ∧ 8191≤p ∧ p≤2^26 ∧ p%3=1 ∧ (c=8191 → p=16381) →
    p∈nextLabel c ∨ prefixFactors.any (fun f => decide (1<f ∧ f<p ∧ f∣p)) = true)

private theorem prefixChecked :
    (1 :: 65537 :: seedOnlyPrefix).all (fun c => (List.range 27).all (prefixTest c)) = true := by
  decide +kernel

theorem seed_only_prefix_closed {c u : ℕ} (hc : c∈1 :: 65537 :: seedOnlyPrefix) (hu : u<27)
    (pos : 0<u) (low : 8191≤2^u*c-1) (hi : 2^u*c-1≤2^26)
    (res : (2^u*c-1)%3=1) (owner : c=8191 → 2^u*c-1=16381) (pp : (2^u*c-1).Prime) :
    2^u*c-1 ∈ (if c=1 ∨ c=65537 then seedOnlyLeaves else seedOnlyPrefix) := by
  have outer := List.all_eq_true.mp prefixChecked c hc
  have data := of_decide_eq_true (List.all_eq_true.mp outer u (List.mem_range.mpr hu))
  rcases data ⟨pos,low,hi,res,owner⟩ with hit | composite
  · exact hit
  · obtain ⟨f,_,hf⟩ := List.any_eq_true.mp composite
    obtain ⟨proper,small,div⟩ := of_decide_eq_true hf
    exact (Nat.not_prime_of_dvd_of_lt div (by clear * - proper; omega) small pp).elim

/-- Rational bounds for the two possible abundance intervals at height 2^26. -/
theorem seed_only_prefix_gap :
    (let B : ℚ := 65536
     let z := B+1
     let X : ℚ := 2^26
     let tail := 8/(X-1)+4/(2^27-2)+8/(3*(2^10*z-2))+2/((1-1/z^2)*z*(z-1))
     let windowSum := (seedOnlyPrefix.map (fun p => 1/(p:ℚ))).sum
     B*(windowSum+tail) < 1298/100 ∧
       B*(windowSum+tail-1/8191-1/16381) < 98/100 ∧
       12+1/B < B*(1/8192+1/16382)) := by decide +kernel

/-- Neither allowed abundance interval can realize a positive normalized
integer exponent, with both analytic error terms retained. -/
theorem seed_only_integer_gap {j : ℕ} {L : ℝ}
    (lo : (j:ℝ)*65536/65537-1/65536 < L)
    (hi : L < (j:ℝ)+1/65536)
    (bands : L < 98/100 ∨ (12+1/65536 < L ∧ L < 1298/100)) : j=0 := by
  rcases bands with small | ⟨above,below⟩
  · by_contra nonzero
    have nj : 1≤j := by omega
    have rj : (1:ℝ)≤j := by exact_mod_cast nj
    linarith
  · by_cases nj : j≤12
    · have rj : (j:ℝ)≤12 := by exact_mod_cast nj
      linarith
    · have rj : (13:ℝ)≤j := by exact_mod_cast (show 13≤j by omega)
      linarith

/-- The only possible small Mersenne leaf index above the roughness
threshold is itself forbidden in the fixed layer. -/
theorem layer_four_no_257 {n m : ℕ} (cand : n∈candidates)
    (ha : padicValNat 2 n = 2^4*m) (hm : Odd m) : ¬257 ∣ m := by
  obtain ⟨s⟩ := candidate_layer_support cand (by decide : 1<4) ha hm
  apply forbidden_multiplier (q:=82241) s ha hm <;> decide +kernel

private theorem simple_row_bound {n p X : ℕ} (perf : ByUnitaryProduct n)
    (ps : p∈simple n) (Xpos : 0<X) (row : X ∣ 2*n) : X.factorization p ≤ 1 := by
  have hn := perf.2.ne'
  have le := (Nat.factorization_le_iff_dvd Xpos.ne' (show 2*n≠0 by positivity)).mpr row p
  rwa [Nat.factorization_mul (by decide) hn,Finsupp.add_apply,Nat.prime_two.factorization,
    Finsupp.single_eq_of_ne (mem_simple ps).2.1,zero_add,(mem_simple ps).2.2] at le

/-- Every prime occurring beyond the fixed Fermat factor is simple, new and
occurs exactly once. The stable exceptional valuation also covers a composite F_t. -/
theorem binary_tail_prime {n t m D p : ℕ} (cand : n∈candidates) (ht : 1<t)
    (ha : padicValNat 2 n=2^t*m) (hm : Odd m)
    (split : 2^(padicValNat 2 n)+1 = Nat.fermatNumber t * D)
    (pp : p.Prime) (pd : p ∣ D) :
    p∈simple n ∧ ¬p ∣ Nat.fermatNumber t ∧ D.factorization p=1 := by
  obtain ⟨s⟩ := candidate_layer_support cand ht ha hm
  have Fn : Nat.fermatNumber t ≠ 0 := Nat.succ_ne_zero _
  have Dn : D≠0 := by intro e; simp [e] at split
  have vd := pp.factorization_pos_of_dvd Dn pd
  have row : p ∣ 2^(padicValNat 2 n)+1 := by rw [split]; exact dvd_mul_of_dvd_right pd _
  have parts := congrArg (fun x : ℕ => x.factorization p) split
  rw [Nat.factorization_mul Fn Dn,Finsupp.add_apply] at parts
  have ne : p≠s.seed := by
    rintro rfl
    have eq := (candidate_binary_seed_valuation cand ht ha hm pp s.seed_mod s.seed_dvd).2
    simp only [Nat.factorization_def _ pp] at parts vd
    clear * - parts vd eq
    omega
  have ps := s.simple_binary p pp row ne
  have cap := simple_row_bound (X:=2^(padicValNat 2 n)+1) (candidate_data cand).1 ps (Nat.succ_pos (2^(padicValNat 2 n))) s.binary
  refine ⟨ps,?_,?_⟩
  · intro h
    have vf := pp.factorization_pos_of_dvd Fn h
    clear * - vd vf parts cap
    omega
  · clear * - vd parts cap
    omega

/-- No prime of the odd multiplier can lie in the binary row. Otherwise
Frobenius and exponent lifting would give two copies at a simple prime. -/
theorem binary_multiplier_no_common_prime {n t m p : ℕ} (cand : n∈candidates) (ht : 1<t)
    (ha : padicValNat 2 n=2^t*m) (hm : Odd m) (pp : p.Prime)
    (pd : p ∣ 2^(padicValNat 2 n)+1) : ¬p ∣ m := by
  obtain ⟨s⟩ := candidate_layer_support cand ht ha hm
  by_cases seed : p=s.seed
  · subst p
    exact (candidate_binary_seed_valuation cand ht ha hm s.seed_prime s.seed_mod s.seed_dvd).1
  have ps := s.simple_binary p pp pd seed
  have cap := simple_row_bound (X:=2^(padicValNat 2 n)+1) (candidate_data cand).1 ps (Nat.succ_pos (2^(padicValNat 2 n))) s.binary
  rw [Nat.factorization_def _ pp] at cap
  rintro ⟨k,hk⟩
  let : Fact p.Prime := ⟨pp⟩
  let x := 2^(2^t*k)
  have shape : 2^(padicValNat 2 n) = x^p := by
    dsimp only [x]
    rw [ha,hk,←pow_mul]
    congr 1
    ac_rfl
  rw [shape] at pd cap
  have dx : p ∣ x+1 := by
    have zero := (ZMod.natCast_eq_zero_iff _ _).mpr pd
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast at zero ⊢
    rwa [ZMod.pow_card] at zero
  have oddp := pp.odd_of_ne_two (mem_simple ps).2.1
  have nb : ¬p ∣ x := fun h => pp.not_dvd_one ((Nat.dvd_add_right h).mp dx)
  have base := pp.factorization_pos_of_dvd (Nat.succ_ne_zero x) dx
  rw [Nat.factorization_def _ pp] at base
  have lift := padicValNat.pow_add_pow oddp dx nb oddp
  simp only [one_pow,padicValNat_self] at lift
  change padicValNat p (x^p+1) ≤ 1 at cap
  change 0 < padicValNat p (x+1) at base
  clear * - cap base lift
  omega

/-- Distinct simple binary roots compete for the same seed valuation. This works
with arbitrary subcollections and includes the exact cost of the binary row itself. -/
theorem binary_root_budget {n t m : ℕ} (cand : n∈candidates) (ht : 1<t)
    (ha : padicValNat 2 n=2^t*m) (hm : Odd m) (s : LayerSupport n t) (T : Finset ℕ)
    (roots : ∀ p∈T, p.Prime ∧ p≠s.seed ∧ p ∣ 2^(padicValNat 2 n)+1) :
    padicValNat s.seed (Nat.fermatNumber t) + (∑ p∈T,(p+1).factorization s.seed) ≤
      n.factorization s.seed := by
  have perf := (candidate_data cand).1
  have ps (p : ℕ) (h : p∈T) := s.simple_binary p (roots p h).1 (roots p h).2.2 (roots p h).2.1
  have apos : 0 < n.factorization 2 := by
    rw [Nat.factorization_def n Nat.prime_two,ha]
    exact Nat.mul_pos (by positivity) hm.pos
  have two := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two,(Nat.prime_two.dvd_iff_one_le_factorization perf.2.ne').mpr apos,perf.2.ne'⟩
  have sub : insert 2 T ⊆ n.primeFactors :=
    Finset.insert_subset two (by intro p h; exact (mem_simple (ps p h)).1)
  have sum := Finset.sum_le_sum_of_subset (f:=shiftWeight n s.seed) sub
  have cost : shiftWeight n s.seed 2 = padicValNat s.seed (Nat.fermatNumber t) := by
    rw [shiftWeight,Nat.factorization_def n Nat.prime_two,Nat.add_comm 1,
      Nat.factorization_def _ s.seed_prime]
    exact (candidate_binary_seed_valuation cand ht ha hm s.seed_prime s.seed_mod s.seed_dvd).2
  have rows : (∑ p∈T,shiftWeight n s.seed p) = ∑ p∈T,(p+1).factorization s.seed := by
    apply Finset.sum_congr rfl
    intro p hp
    simp only [shiftWeight,(mem_simple (ps p hp)).2.2,pow_one,Nat.add_comm 1 p]
  have fresh : 2 ∉ T := fun h => (mem_simple (ps 2 h)).2.1 rfl
  have ne2 : s.seed≠2 := by have := s.lower_seed; unfold lower at this; have : (2:ℕ)^3≤2^(t+2) := Nat.pow_le_pow_right (by decide) (by omega); omega
  rwa [Finset.sum_insert fresh,cost,rows,show (∑ p∈n.primeFactors,shiftWeight n s.seed p) =
    n.factorization s.seed from Erdos1052SeedFactors.valuation_sum perf ne2] at sum

private def directFactors : List (ℕ × ℕ) := [
  (7,449),(11,5304641),(13,23877647873),(17,5441),(19,7798338113),
  (23,76392570609857),(29,748264961),(31,251969),
  (37,31474859175390153735107856059776876864094488913562623409377402922304455233),
  (41,47402561),(43,2753),(47,4810716907835700161),
  (53,3408818505565834978224383921527937),(61,21251836487537653646842236161),
  (67,107201),(71,1131310334243254039205306375735433068430199247442881),(73,4673)]

private def shiftedFactors : List (ℕ × ℕ × ℕ) := [
  (3,22253377,7),(5,414721,7),(59,33803203708913089579238660220728641,13),
  (79,329206353952848706811958574981534811137,13),(83,339430154689,5),
  (89,73464178473865711374011713,29)]

private def directTest (x : ℕ × ℕ) := decide
  (x.2 ∣ 2^(16*x.1)+1 ∧ x.2%3=2 ∧ ¬2 ∣ x.2 ∧ ¬5 ∣ x.2 ∧ x.2.Coprime 65537)

private def shiftedTest (x : ℕ × ℕ × ℕ) :=
  let p := x.2.1
  let q := x.2.2
  decide (p ∣ 2^(16*x.1)+1 ∧ 44089<p ∧ p%3=1 ∧ q ∣ p+1 ∧
    (q=5 ∨ q=7 ∨ (q.Prime ∧ q<152 ∧ q≠2 ∧ q≠3 ∧ q≠5 ∧ q≠7 ∧ q≠19 ∧ q≠31)))

private def shiftCertificates : List Entry := [
  (2,1,[]),
  (3,2,[2]),
  (5,2,[2,2]),
  (7,3,[2,3]),
  (11,2,[2,5]),
  (13,2,[2,2,3]),
  (17,3,[2,2,2,2]),
  (19,2,[2,3,3]),
  (23,5,[2,11]),
  (29,2,[2,2,7]),
  (37,2,[2,2,3,3]),
  (41,6,[2,2,2,5]),
  (47,5,[2,23]),
  (53,2,[2,2,13]),
  (59,2,[2,29]),
  (61,2,[2,2,3,5]),
  (67,2,[2,3,11]),
  (71,7,[2,5,7]),
  (79,3,[2,3,13]),
  (83,2,[2,41]),
  (89,3,[2,2,2,11]),
  (101,2,[2,2,5,5]),
  (109,6,[2,2,3,3,3]),
  (127,3,[2,3,3,7]),
  (137,3,[2,2,2,17]),
  (149,2,[2,2,37]),
  (461,2,[2,2,5,23]),
  (509,2,[2,2,127]),
  (607,3,[2,3,101]),
  (673,5,[2,2,2,2,2,3,7]),
  (677,2,[2,2,13,13]),
  (1019,2,[2,509]),
  (2039,7,[2,1019]),
  (2693,2,[2,2,673]),
  (5387,2,[2,2693]),
  (7243,2,[2,3,17,71]),
  (15053,2,[2,2,53,71]),
  (15401,6,[2,2,2,5,5,7,11]),
  (26501,2,[2,2,5,5,5,53]),
  (51817,10,[2,2,2,3,17,127]),
  (93427,2,[2,3,23,677]),
  (115903,3,[2,3,3,47,137]),
  (127301,2,[2,2,5,5,19,67]),
  (207269,2,[2,2,51817]),
  (414721,13,[2,2,2,2,2,2,2,2,2,2,3,3,3,3,5]),
  (796801,7,[2,2,2,2,2,2,2,3,5,5,83]),
  (8705299,7,[2,3,7,207269]),
  (22253377,5,[2,2,2,2,2,2,3,115903]),
  (172109017,5,[2,2,2,3,3,3,796801]),
  (1475826227,2,[2,7,47,149,15053]),
  (3134061263,5,[2,29,2039,26501]),
  (5851706579,2,[2,17,172109017]),
  (339430154689,7,[2,2,2,2,2,2,3,3,83,461,15401]),
  (12617730644839,3,[2,3,11,61,3134061263]),
  (872056237387443473,3,[2,2,2,2,7,13,19,5387,5851706579]),
  (12254213824961188411,3,[2,3,3,3,3,5,11,109,12617730644839]),
  (477685305307595397511,3,[2,3,3,5,17,53,7243,93427,8705299]),
  (73464178473865711374011713,5,[2,2,2,2,2,2,3,3,3,89,477685305307595397511]),
  (507421419907334834410452157,2,[2,2,3,17,37,127,607,872056237387443473]),
  (33803203708913089579238660220728641,41,[2,2,2,2,2,2,3,3,5,11,59,1475826227,12254213824961188411]),
  (329206353952848706811958574981534811137,5,[2,2,2,2,2,2,2,2,2,2,3,3,7,79,127301,507421419907334834410452157])]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2400000 in
private theorem shiftCertificates_ok :
    shiftCertificates.all (validEntryWithFuel 128 (shiftCertificates.map Prod.fst)) = true := by
  decide +kernel

private theorem direct_ok : directFactors.all directTest = true := by decide +kernel
private theorem shifted_ok : shiftedFactors.all shiftedTest = true := by decide +kernel

/-- Every prime divisor of an actual odd multiplier in layer four is at least 97. -/
theorem layer_four_multiplier_rough {n m d : ℕ} (cand : n ∈ candidates)
    (ha : padicValNat 2 n = 2^4*m) (hm : Odd m) (dp : d.Prime) (dm : d ∣ m) : 97 ≤ d := by
  by_contra! small
  obtain ⟨s⟩ := candidate_layer_support cand (by decide : 1<4) ha hm
  have cover : (List.range 97).all (fun r => decide (r.Prime →
      r=2 ∨ r ∈ directFactors.map Prod.fst ∨ r ∈ shiftedFactors.map Prod.fst)) = true := by
    decide +kernel
  rcases of_decide_eq_true (List.all_eq_true.mp cover d (List.mem_range.mpr small)) dp with
    rfl | direct | shifted
  · obtain ⟨j,hj⟩ := hm
    omega
  · obtain ⟨⟨d,q⟩,mem,rfl⟩ := List.mem_map.mp direct
    obtain ⟨row,res,two,five,cop⟩ := of_decide_eq_true (List.all_eq_true.mp direct_ok _ mem)
    exact forbidden_multiplier s ha hm row res two five cop dm
  · obtain ⟨⟨d,p,q⟩,mem,rfl⟩ := List.mem_map.mp shifted
    obtain ⟨row,big,pm,dv,reason⟩ := of_decide_eq_true (List.all_eq_true.mp shifted_ok _ mem)
    have labels : shiftedFactors.all (fun x => decide (x.2.1 ∈ shiftCertificates.map Prod.fst)) = true :=
      by decide +kernel
    have pp := lucas_sound 128 shiftCertificates shiftCertificates_ok p
      (of_decide_eq_true (List.all_eq_true.mp labels _ mem))
    obtain ⟨pn,five,seven,_⟩ := s.shift_of_dvd p pp (row.trans (s.divisor_row ha hm dm)) big pm
    rcases reason with rfl | rfl | ⟨qp,lo,ne2,ne3,ne5,ne7,ne19,ne31⟩
    · exact five dv
    · exact seven dv
    · rcases s.small q qp (dv.trans pn) lo with h|h|h|h|h|h
      · exact ne2 h
      · exact ne3 h
      · exact ne5 h
      · exact ne7 h
      · exact ne19 h
      · exact ne31 h

/-- The least-prime condition for a pure doubling forest is impossible in
layer four: the complete fixed number 65536-1 misses every multiplier prime. -/
theorem layer_four_no_base_minus_one_factor {n m d : ℕ} (cand : n∈candidates)
    (ha : padicValNat 2 n = 2^4*m) (hm : Odd m) (dp : d.Prime) (dm : d∣m) :
    ¬d ∣ 65535 := by
  have low := layer_four_multiplier_rough cand ha hm dp dm
  intro hit
  rcases dp.dvd_mul.mp (show d ∣ 255*257 from hit) with small | last
  · rcases dp.dvd_mul.mp (show d ∣ 15*17 from small) with h | h
    · have := Nat.le_of_dvd (by decide : 0<15) h
      omega
    · have := Nat.le_of_dvd (by decide : 0<17) h
      omega
  · have eq := (Nat.prime_dvd_prime_iff_eq dp (by decide +kernel : Nat.Prime 257)).mp last
    exact layer_four_no_257 cand ha hm (eq ▸ dm)

theorem layer_four_multiplier_gap {n m : ℕ} (cand : n ∈ candidates)
    (ha : padicValNat 2 n = 2^4*m) (hm : Odd m) : m=1 ∨ 97≤m := by
  by_cases h : m=1
  · exact Or.inl h
  · have low := layer_four_multiplier_rough cand ha hm (Nat.minFac_prime h) (Nat.minFac_dvd m)
    have pos : 0<m := by obtain ⟨j,hj⟩ := hm; omega
    exact Or.inr (low.trans (Nat.le_of_dvd pos (Nat.minFac_dvd m)))

end Erdos1052LayerCuts
