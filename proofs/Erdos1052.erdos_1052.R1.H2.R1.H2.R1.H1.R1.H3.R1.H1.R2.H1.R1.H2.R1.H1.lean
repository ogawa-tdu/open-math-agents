import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H1_R1_H2_R1
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.ReduceModChar
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.List.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.List.Chain
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Nat.Prime.Factorial

/-!
# Repeated prime factors in the Erdős 1052 branch

For a unitary perfect number satisfying the hypotheses in this step,
19867 does not divide the number, and its repeated odd primes are exactly
3967 and two further primes z and w. A reciprocal-sum estimate and a
finite sieve restrict w to the explicit list in the statement.
-/

/-! ## Component `Erdos1052_H2_Exclusion` -/

section

/-! ## Component `Erdos1052_H2_Seed` -/

section

/-!
The earlier supplier-balance argument was developed for the repeated-3967
branch of #55857. It derives the exponent restrictions used below. It also
records the stronger binary exponent and third-prime bounds.
-/

namespace Erdos1052H2Supply

/-- The product of the unitary-divisor factors is twice the positive integer n. -/
def ByUnitaryProduct (n : ℕ) : Prop :=
  (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) ∧ 0 < n


open Finset

private lemma certify_prime {p a : ℕ} (fs : List (ℕ × ℕ))
    (hprod : (fs.map (fun f => f.1 ^ f.2)).prod = p - 1)
    (hprimes : ∀ f ∈ fs, Nat.Prime f.1) (hall : (a : ZMod p) ^ (p - 1) = 1)
    (htest : ∀ f ∈ fs, (a : ZMod p) ^ ((p - 1) / f.1) ≠ 1) : p.Prime := by
  apply lucas_primality p (a : ZMod p) hall
  intro q hq hd
  rw [← hprod] at hd
  obtain ⟨v, hv, hqv⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hv
  exact (Nat.prime_dvd_prime_iff_eq hq (hprimes f hf)).mp (hq.dvd_of_dvd_pow hqv) ▸ htest f hf

private theorem prime_29917 : Nat.Prime 29917 := by
  apply certify_prime (a := 2) [(2, 2), (3, 3), (277, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

private theorem prime_105071 : Nat.Prime 105071 := by
  apply certify_prime (a := 7) [(2, 1), (5, 1), (7, 1), (19, 1), (79, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

private theorem prime_48930306159563 : Nat.Prime 48930306159563 := by
  apply certify_prime (a := 2) [(2, 1), (43, 1), (181, 1), (29917, 1), (105071, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact prime_29917
    · exact prime_105071
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

private theorem seed_exclude_of_odd_cofactor {q a b t : ℕ}
    (hp : q.Prime) (hq : 2 < q) (hfac : q - 1 = b * t)
    (ht : Odd t) (hb : b ∣ a) : ¬ q ∣ 2 ^ a + 1 := by
  let : Fact q.Prime := ⟨hp⟩
  let : Fact (2 < q) := ⟨hq⟩
  have h2 : (2 : ZMod q) ≠ 0 := by
    intro hz
    have hdiv : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using hz)
    exact (not_le_of_gt hq) (Nat.le_of_dvd (by decide) hdiv)
  obtain ⟨c, rfl⟩ := hb
  intro hd
  have h := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at h
  have hneg : (2 : ZMod q) ^ (b * c) = -1 := eq_neg_of_add_eq_zero_left h
  have he : (b * c) * t = (q - 1) * c := by rw [hfac]; ac_rfl
  apply ZMod.neg_one_ne_one (n := q)
  calc
    (-1 : ZMod q) = (-1 : ZMod q) ^ t := ht.neg_one_pow.symm
    _ = ((2 : ZMod q) ^ (b * c)) ^ t := by rw [hneg]
    _ = ((2 : ZMod q) ^ (q - 1)) ^ c := by rw [← pow_mul, he, pow_mul]
    _ = 1 := by rw [ZMod.pow_card_sub_one_eq_one h2, one_pow]

private theorem forced_factor {n p r : ℕ} (hn : n ≠ 0)
    (hprod : ∏ z ∈ n.primeFactors, (1 + z ^ n.factorization z) = 2 * n)
    (hp : p.Prime) (hpn : p ∣ n) (hr : r.Prime) (hr2 : r ≠ 2)
    (hdiv : r ∣ 1 + p ^ n.factorization p) : r ∣ n := by
  have hmem := Nat.mem_primeFactors.mpr ⟨hp,hpn,hn⟩
  have h := Finset.dvd_prod_of_mem (fun z => 1 + z ^ n.factorization z) hmem
  rw [hprod] at h
  exact (hr.dvd_mul.mp (hdiv.trans h)).resolve_left
    (fun hd => hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hd))

private theorem power_residue {b p e k r : ℕ} [NeZero p] (he : e % k = r)
    (hk : (b : ZMod p) ^ k = 1) (hr : 1 + (b : ZMod p) ^ r = 0) :
    p ∣ 1 + b ^ e := by
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  have h : e = r + k * (e / k) := by rw [←he, Nat.mod_add_div]
  rw [h, pow_add, pow_mul, hk, one_pow, mul_one]
  exact hr


private theorem exp_one {n p : ℕ} {S : Finset ℕ} (hn : n ≠ 0)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hp : p.Prime) (h2 : p ≠ 2) (hd : p ∣ n) (hnot : p ∉ S) : n.factorization p = 1 := by
  have hpos := hp.factorization_pos_of_dvd hn hd
  have hlt : ¬ 2 ≤ n.factorization p := fun he => hnot ((hS p).mpr
    ⟨hp,h2,(hp.pow_dvd_iff_le_factorization hn).mpr he⟩)
  omega

/-- The two fixed prime factors of 3967^43 + 1 force four distinct members
of S. On the repeated-3967 branch, the presence of 19867 permits only three. -/
private theorem exclude43_of_seed {n : ℕ} {S : Finset ℕ}
    (perf : ByUnitaryProduct n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hx : 3967 ∈ S)
    (hgap : ∀ z ∈ S, z ≠ 3967 → 7756 ≤ z)
    (hgap4 : ∀ z ∈ S, z ≠ 3967 → 4 ≤ S.card → 50003 ≤ z)
    (hseed : ∃ z ∈ S, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2)
    (ha : 2 ∣ padicValNat 2 n)
    (h23 : ¬ 23 ∣ n) (h139 : ¬ 139 ∣ n)
    (ho : Odd (n.factorization 3967)) : ¬ 43 ∣ n.factorization 3967 := by
  intro hd
  have hn := perf.2.ne'
  have hprod := perf.1
  have hxdiv := (dvd_pow_self 3967 (by decide : 2 ≠ 0)).trans ((hS _).mp hx).2.2
  have residue (e : ℕ) (hodd : Odd e) (hdiv : 43 ∣ e) : e % 86 = 43 := by
    have hf := Nat.odd_iff.mp hodd
    omega
  have propagate43 (p : ℕ) [NeZero p] (hp : p.Prime) (hp2 : p ≠ 2)
      (hsquare : (3967 : ZMod p)^86 = 1) (hminus : 1 + (3967 : ZMod p)^43 = 0) : p ∣ n :=
    forced_factor hn hprod (by norm_num : Nat.Prime 3967) hxdiv hp hp2
      (power_residue (residue _ ho hd) hsquare hminus)
  have hp : Nat.Prime 19867 := by norm_num
  have hpdiv := propagate43 19867 hp (by decide) (by reduce_mod_char) (by reduce_mod_char)
  have hPin : 19867 ∈ S := by
    by_contra hout
    have he := exp_one hn hS hp (by decide) hpdiv hout
    have hr : Nat.Prime 4967 := by norm_num
    have hrdiv := forced_factor hn hprod hp hpdiv hr (by decide) (by rw [he, pow_one]; decide)
    have hrout : 4967 ∉ S := fun hm => (by decide : ¬ 7756 ≤ 4967) (hgap _ hm (by decide))
    have her := exp_one hn hS hr (by decide) hrdiv hrout
    exact h23 (forced_factor hn hprod hr hrdiv (by norm_num : Nat.Prime 23)
      (by decide) (by rw [her, pow_one]; decide))
  have hQ := prime_48930306159563
  have hQdiv := propagate43 48930306159563 hQ (by decide) (by reduce_mod_char) (by reduce_mod_char)
  have hQin : 48930306159563 ∈ S := by
    by_contra hout
    have he := exp_one hn hS hQ (by decide) hQdiv hout
    exact h139 (forced_factor hn hprod hQ hQdiv (by norm_num : Nat.Prime 139)
      (by decide) (by rw [he, pow_one]; decide))
  have hQnotseed : ¬ 48930306159563 ∣ 2 ^ padicValNat 2 n + 1 :=
    seed_exclude_of_odd_cofactor (b := 2) (t := 24465153079781) hQ (by decide)
      (by decide) (Nat.odd_iff.mpr (by decide)) ha
  obtain ⟨z,hz,hzd,hzm⟩ := hseed
  let T : Finset ℕ := {3967,19867,48930306159563}
  have sub : T ⊆ S := by
    simpa only [T, Finset.insert_subset_iff, Finset.singleton_subset_iff] using
      And.intro hx (And.intro hPin hQin)
  have hzout : z ∉ T := by
    simp only [T, Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl | rfl | rfl)
    · exact (by decide : 3967 % 3 ≠ 2) hzm
    · exact (by decide : 19867 % 3 ≠ 2) hzm
    · exact hQnotseed hzd
  have hcT : T.card = 3 := by decide
  have hle := Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨hz,sub⟩)
  rw [Finset.card_insert_of_notMem hzout, hcT] at hle
  exact (by decide : ¬ 50003 ≤ 19867) (hgap4 _ hPin (by decide) hle)

/-- The exponent of 3967 cannot be divisible by 43 under the assumptions
of H2 of PR 55857. The hypotheses listed here are the ones used. -/
theorem exponent_3967_not_divisible_by_43 {n : ℕ} {S : Finset ℕ}
    (perf : ByUnitaryProduct n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hadm : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hcap : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (hN : ∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z))
    (h16 : 16 ∣ padicValNat 2 n)
    (hsmall : ∀ q : ℕ, q.Prime → q ∣ n → q < 152 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31)
    (hx : 3967 ∈ S)
    (hgap : ∀ z ∈ S, z ≠ 3967 → 7756 ≤ z ∧
      (3 ≤ S.card → 15292 ≤ z) ∧ (4 ≤ S.card → 50003 ≤ z))
    (ho : Odd (n.factorization 3967)) : ¬ 43 ∣ n.factorization 3967 := by
  have seed := (hN S (by intro p hp; exact hp) (fun p hp => ⟨((hS p).mp hp).1, hadm p hp⟩) hcap).1
  have forbidden (q : ℕ) (hq : q.Prime) (hlt : q < 152)
      (hnot : ¬(q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31)) : ¬ q ∣ n :=
    fun hd => hnot (hsmall q hq hd hlt)
  exact exclude43_of_seed perf hS hx (fun z hz h => (hgap z hz h).1)
    (fun z hz h => (hgap z hz h).2.2) seed ((by decide : 2 ∣ 16).trans h16)
    (forbidden 23 (by norm_num) (by decide) (by decide))
    (forbidden 139 (by norm_num) (by decide) (by decide)) ho

private theorem prime_2129 : Nat.Prime 2129 := by
  apply certify_prime (a := 3) [(2, 4), (7, 1), (19, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

private theorem prime_4259 : Nat.Prime 4259 := by
  apply certify_prime (a := 2) [(2, 1), (2129, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact (by norm_num)
    · exact prime_2129
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

private theorem prime_971053 : Nat.Prime 971053 := by
  apply certify_prime (a := 6) [(2, 2), (3, 1), (19, 1), (4259, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact prime_4259
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

private theorem prime_503 : Nat.Prime 503 := by
  apply certify_prime (a := 5) [(2, 1), (251, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

private theorem prime_10061 : Nat.Prime 10061 := by
  apply certify_prime (a := 3) [(2, 2), (5, 1), (503, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact prime_503
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

private theorem prime_20123 : Nat.Prime 20123 := by
  apply certify_prime (a := 2) [(2, 1), (10061, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact (by norm_num)
    · exact prime_10061
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

private theorem prime_4749029 : Nat.Prime 4749029 := by
  apply certify_prime (a := 2) [(2, 2), (59, 1), (20123, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact prime_20123
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

private theorem prime_10466859917 : Nat.Prime 10466859917 := by
  apply certify_prime (a := 2) [(2, 2), (19, 1), (29, 1), (4749029, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact prime_4749029
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

private theorem prime_619 : Nat.Prime 619 := by
  apply certify_prime (a := 2) [(2, 1), (3, 1), (103, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

private theorem prime_2477 : Nat.Prime 2477 := by
  apply certify_prime (a := 2) [(2, 2), (619, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact (by norm_num)
    · exact prime_619
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

private theorem prime_141397771469 : Nat.Prime 141397771469 := by
  apply certify_prime (a := 2) [(2, 2), (19, 1), (71, 2), (149, 1), (2477, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact prime_2477
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

private theorem seed_exclude_thirteen {q a : ℕ} (hp : q.Prime)
    (hq : q % 32 = 13) (ha : 16 ∣ a) : ¬ q ∣ 2 ^ a + 1 := by
  apply seed_exclude_of_odd_cofactor (b := 4) (t := (q - 1) / 4) hp (by omega)
  · omega
  · exact Nat.odd_iff.mpr (by omega)
  · omega

private theorem force_squareful {n p u v : ℕ} (hn : n ≠ 0)
    (hprod : ∏ z ∈ n.primeFactors, (1 + z ^ n.factorization z) = 2 * n)
    (hp : p.Prime) (hpn : p ∣ n) (hu : u.Prime) (hun : u ∣ n)
    (hpu : p ≠ u) (hue : n.factorization u = 1)
    (hv : v.Prime) (hve : n.factorization v = 1)
    (hodd : (v ^ 2).Coprime 2) (hvp : v ∣ 1 + p) (hvu : v ∣ 1 + u) :
    p ^ 2 ∣ n := by
  apply (hp.pow_dvd_iff_le_factorization hn).mpr
  by_contra! hsmall
  have hpos := hp.factorization_pos_of_dvd hn hpn
  have hpe : n.factorization p = 1 := by omega
  have hsub : ({p,u} : Finset ℕ) ⊆ n.primeFactors := by
    simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using And.intro (Nat.mem_primeFactors.mpr ⟨hp,hpn,hn⟩)
      (Nat.mem_primeFactors.mpr ⟨hu,hun,hn⟩)
  have h := Finset.prod_dvd_prod_of_subset _ _ (fun z => 1 + z ^ n.factorization z) hsub
  rw [hprod, Finset.prod_insert (by simpa using hpu), Finset.prod_singleton,
    hpe, hue, pow_one, pow_one] at h
  have hsq : v ^ 2 ∣ 2 * n := by simpa [pow_two] using (Nat.mul_dvd_mul hvp hvu).trans h
  have hle := (hv.pow_dvd_iff_le_factorization hn).mp (hodd.dvd_of_dvd_mul_left hsq)
  omega

/-- An odd exponent at 3967 in this repeated-prime branch is coprime to 19. -/
theorem nineteen_not_dvd {n : ℕ} {S : Finset ℕ}
    (perf : ByUnitaryProduct n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hlarge : ∀ p ∈ S, 128 ≤ p) (hcard : S.card ≤ 4)
    (hseed : ∃ z ∈ S, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2)
    (hx : 3967 ∈ S) (h3 : 3 ∣ n) (h5 : 5 ∣ n)
    (hsmall : ∀ p : ℕ, p.Prime → p ∣ n → p < 152 →
      p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 19 ∨ p = 31)
    (h16 : 16 ∣ padicValNat 2 n) (ho : Odd (n.factorization 3967)) :
    ¬ 19 ∣ n.factorization 3967 := by
  intro hd
  obtain ⟨z,hz,hzd,hzm⟩ := hseed
  have hzp := ((hS z).mp hz).1
  have hn := perf.2.ne'
  have hprod := perf.1
  have hh := Nat.odd_iff.mp ho
  have he19 : n.factorization 3967 % 38 = 19 := by omega
  have hd3967 := (dvd_pow_self 3967 (by decide : 2 ≠ 0)).trans ((hS _).mp hx).2.2
  have propagated (q : ℕ) [NeZero q] (hq : q.Prime) (h2 : q ≠ 2)
      (hc : (3967 : ZMod q) ^ 38 = 1) (hr : 1 + (3967 : ZMod q)^19 = 0) : q ∣ n :=
    forced_factor hn hprod (by norm_num : Nat.Prime 3967) hd3967 hq h2
      (power_residue he19 hc hr)
  have force_from_small (q r : ℕ) (hq : q.Prime) (h2 : q ≠ 2) (hqn : q ∣ n)
      (hr : r.Prime) (hr2 : r ≠ 2) (hdiv : r ∣ 1 + q) (hforbid : ¬ r ∣ n) : q ∈ S := by
    by_contra hnot
    have heq := exp_one hn hS hq h2 hqn hnot
    exact hforbid (forced_factor hn hprod hq hqn hr hr2 (by rw [heq, pow_one]; exact hdiv))
  have hn139 : ¬ 139 ∣ n := fun h => (by decide : ¬ (139 = 2 ∨ 139 = 3 ∨ 139 = 5 ∨
    139 = 7 ∨ 139 = 19 ∨ 139 = 31)) (hsmall 139 (by norm_num) h (by decide))
  have hn23 : ¬ 23 ∣ n := fun h => (by decide : ¬ (23 = 2 ∨ 23 = 3 ∨ 23 = 5 ∨
    23 = 7 ∨ 23 = 19 ∨ 23 = 31)) (hsmall 23 (by norm_num) h (by decide))
  have hq1 := propagated _ prime_971053 (by decide) (by decide) (by decide)
  have hq2 := propagated _ prime_10466859917 (by decide) (by decide) (by decide)
  have hq3 := propagated _ prime_141397771469 (by decide) (by decide) (by decide)
  have hm1 := force_from_small _ 139 prime_971053 (by decide) hq1 (by norm_num)
    (by decide) (by decide) hn139
  have hm2 := force_from_small _ 23 prime_10466859917 (by decide) hq2 (by norm_num)
    (by decide) (by decide) hn23
  have outside (p : ℕ) (hp : p < 128) : p ∉ S := fun hm => (Nat.not_le_of_lt hp) (hlarge p hm)
  have he3 := exp_one hn hS (by norm_num : Nat.Prime 3) (by decide) h3 (outside 3 (by decide))
  have he5 := exp_one hn hS (by norm_num : Nat.Prime 5) (by decide) h5 (outside 5 (by decide))
  have hm3 : 141397771469 ∈ S := (hS _).mpr ⟨prime_141397771469, by decide,
    force_squareful hn hprod prime_141397771469 hq3 (by norm_num : Nat.Prime 5) h5
      (by decide) he5 (by norm_num : Nat.Prime 3) he3 (by decide) (by decide) (by decide)⟩
  let B : Finset ℕ := {3967, 971053, 10466859917, 141397771469}
  have hBS : B ⊆ S := by
    simpa only [B, Finset.insert_subset_iff, Finset.singleton_subset_iff] using
      And.intro hx (And.intro hm1 (And.intro hm2 hm3))
  have hzmod : z % 32 ≠ 13 := fun h => seed_exclude_thirteen hzp h h16 hzd
  have hzB : z ∉ B := by
    simp only [B, Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl | rfl | rfl | rfl)
    · exact (by decide : 3967 % 3 ≠ 2) hzm
    · exact hzmod (by decide)
    · exact hzmod (by decide)
    · exact hzmod (by decide)
  have hcB : B.card = 4 := by decide
  have hle := Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨hz,hBS⟩)
  rw [Finset.card_insert_of_notMem hzB, hcB] at hle
  exact (by decide : ¬ (4 + 1 ≤ 4)) (hle.trans hcard)

private theorem pow16_dvd (a : ℕ) (ha : 16 ∣ a) (he : a % 64 ≠ 32)
    (hnot : ¬ 64 ∣ a) : 65537 ∣ 1 + 2 ^ a := by
  apply power_residue (b:=2) (p:=65537) (e:=a) (k:=32) (r:=16) (by omega) (by reduce_mod_char) (by reduce_mod_char)

private theorem dvd2_of (n : ℕ) (hn : ¬ 64 ∣ padicValNat 2 n) : 2 ∣ n := by
  by_contra h
  have hz := Nat.factorization_eq_zero_of_not_dvd h
  rw [Nat.factorization_def n Nat.prime_two] at hz
  apply hn
  rw [hz]
  exact dvd_zero _

private theorem exclude_three_weights {S : Finset ℕ}
    (hsize : ∀ z ∈ S, S.card + 3 ≤ z)
    (hcap : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (h3967 : 3967 ∈ S) (h19867 : 19867 ∈ S) (h65537 : 65537 ∈ S) : False := by
  have sub : ({3967, 19867, 65537} : Finset ℕ) ⊆ S := by
    simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using
      And.intro h3967 (And.intro h19867 h65537)
  have hc : 3 ≤ S.card := by
    calc
      3 = ({3967, 19867, 65537} : Finset ℕ).card := by decide
      _ ≤ S.card := Finset.card_le_card sub
  have hcq : (3 : ℚ) ≤ S.card := by exact_mod_cast hc
  have pos (z : ℕ) (hz : z ∈ S) : 0 < (z : ℚ) - 2 - S.card := by
    have h : (S.card : ℚ) + 3 ≤ z := by exact_mod_cast hsize z hz
    linarith
  have lower (z : ℕ) (hz : z ∈ S) :
      1 ≤ ((z : ℚ) + 1) / ((z : ℚ) - 2 - S.card) := by
    rw [le_div_iff₀ (pos z hz)]
    linarith
  have small (z : ℕ) (hz : z ∈ S) : 0 ≤ ((z : ℚ) + 1) / ((z : ℚ) - 5) := by
    exact div_nonneg (by positivity) (by linarith [pos z hz])
  have grow (z : ℕ) (hz : z ∈ S) :
      ((z : ℚ) + 1) / ((z : ℚ) - 5) ≤ ((z : ℚ) + 1) / ((z : ℚ) - 2 - S.card) := by
    apply div_le_div_of_nonneg_left (by positivity) (pos z hz)
    linarith
  have hpartial := Finset.prod_le_prod_of_subset_of_one_le sub
    (fun z hz => zero_le_one.trans (lower z (sub hz))) (fun z hz _ => lower z hz)
  have hb : (∏ z ∈ ({3967,19867,65537} : Finset ℕ), (((z : ℚ)+1) / ((z : ℚ)-5))) ≤ 2101/2097 :=
    (Finset.prod_le_prod (fun z hz => small z (sub hz)) (fun z hz => grow z (sub hz))).trans
      (hpartial.trans hcap)
  norm_num [Finset.prod_insert] at hb

private theorem residue_two_mod_four {e : ℕ} (hh : e % 2 = 0) (hf : ¬ 4 ∣ e) :
    e % 4 = 2 := by omega

private theorem prime_4967 : Nat.Prime 4967 := by
  apply certify_prime (a := 5) [(2, 1), (13, 1), (191, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

private theorem prime_1987 : Nat.Prime 1987 := by
  apply certify_prime (a := 2) [(2, 1), (3, 1), (331, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

private theorem prime_39469769 : Nat.Prime 39469769 := by
  apply certify_prime (a := 3) [(2, 3), (13, 1), (191, 1), (1987, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact prime_1987
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

private theorem prime_77893132850970361 : Nat.Prime 77893132850970361 := by
  apply certify_prime (a := 23) [(2, 3), (3, 1), (5, 1), (7, 1), (11, 1), (43, 1), (4967, 1), (39469769, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact prime_4967
    · exact prime_39469769
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

private theorem positive_four_implies_two {e : ℕ} (he : 0 < e) (h : 4 ∣ e) :
    2 ≤ e := by omega

private theorem residue_four_mod_eight {e : ℕ} (h1 : 4 ∣ e) (h2 : ¬ 8 ∣ e) :
    e % 8 = 4 := by omega

private theorem residue_eight_mod_sixteen {e : ℕ} (h1 : 8 ∣ e) (h2 : ¬ 16 ∣ e) :
    e % 16 = 8 := by omega

private theorem residue_sixteen_mod_thirtytwo {e : ℕ} (h1 : 16 ∣ e) (h2 : ¬ 32 ∣ e) :
    e % 32 = 16 := by omega

private theorem even_exponent_19867_of_prime_dividing {n : ℕ} {S : Finset ℕ}
    (perf : ByUnitaryProduct n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hgap : ∀ z ∈ S, z ≠ 3967 → 7756 ≤ z)
    (h23 : ¬ 23 ∣ n)
    (hu : 19867 ∣ n) :
    0 < n.factorization 19867 ∧ Even (n.factorization 19867) := by
  have hn := perf.2.ne'
  have hprod := perf.1
  have hp : Nat.Prime 19867 := by norm_num
  refine ⟨hp.factorization_pos_of_dvd hn hu, Nat.even_iff.mpr ?_⟩
  by_contra he
  have hrem : n.factorization 19867 % 2 = 1 := by omega
  have hr : 4967 ∣ 1 + 19867 ^ n.factorization 19867 :=
    power_residue (b:=19867) (p:=4967) (k:=2) (r:=1) hrem (by reduce_mod_char) (by reduce_mod_char)
  have h4967 : Nat.Prime 4967 := by norm_num
  have hdiv4967 := forced_factor hn hprod hp hu h4967 (by decide) hr
  have hmiss : 4967 ∉ S := fun h => (by decide : ¬ 7756 ≤ 4967) (hgap _ h (by decide))
  have hsimple := exp_one hn hS h4967 (by decide) hdiv4967 hmiss
  exact h23 (forced_factor hn hprod h4967 hdiv4967 (by norm_num : Nat.Prime 23)
    (by decide) (by rw [hsimple,pow_one]; decide))

private theorem four_dvd_exponent_19867_of_prime_dividing {n : ℕ} {S : Finset ℕ}
    (perf : ByUnitaryProduct n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hgap : ∀ z ∈ S, z ≠ 3967 → 7756 ≤ z)
    (h23 : ¬ 23 ∣ n) (h5 : 5 ∣ n) (h19 : 19 ∣ n)
    (hu : 19867 ∣ n) :
    0 < n.factorization 19867 ∧ 4 ∣ n.factorization 19867 := by
  obtain ⟨hpos, heven⟩ := even_exponent_19867_of_prime_dividing perf hS hgap h23 hu
  refine ⟨hpos, ?_⟩
  by_contra hnot
  have he := Nat.even_iff.mp heven
  have htwo : n.factorization 19867 % 4 = 2 := residue_two_mod_four he hnot
  have hn := perf.2.ne'
  have hprod := perf.1
  have hp : Nat.Prime 19867 := by norm_num
  have simple {p : ℕ} (hp : p.Prime) (hd : p ∣ n) (hp2 : p ≠ 2)
      (hlt : p < 7756) (hne : p ≠ 3967) : n.factorization p = 1 :=
    exp_one hn hS hp hp2 hd (fun h => (Nat.not_le_of_lt hlt) (hgap p h hne))
  have he19 := simple (by norm_num : Nat.Prime 19) h19 (by decide) (by decide) (by decide)
  have he5 := simple (by norm_num : Nat.Prime 5) h5 (by decide) (by decide) (by decide)
  have sub : ({19867,19} : Finset ℕ) ⊆ n.primeFactors := by
    simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using
      And.intro (Nat.mem_primeFactors.mpr ⟨hp,hu,hn⟩)
        (Nat.mem_primeFactors.mpr ⟨(by norm_num : Nat.Prime 19),h19,hn⟩)
  have h := Finset.prod_dvd_prod_of_subset _ _ (fun z => 1 + z ^ n.factorization z) sub
  rw [hprod, Finset.prod_insert (by decide), Finset.prod_singleton, he19, pow_one] at h
  have divfirst : 5 ∣ 1 + 19867 ^ n.factorization 19867 :=
    power_residue (b:=19867) (p:=5) (k:=4) (r:=2) htwo (by reduce_mod_char) (by reduce_mod_char)
  have divsq : 5 ^ 2 ∣ 2 * n := by
    simpa [pow_two] using (Nat.mul_dvd_mul divfirst (by decide : 5 ∣ 1 + 19)).trans h
  have divn := (by decide : (5 ^ 2).Coprime 2).dvd_of_dvd_mul_left divsq
  have hle := ((by norm_num : Nat.Prime 5).pow_dvd_iff_le_factorization hn).mp divn
  rw [he5] at hle
  exact (by decide : ¬ (2 : ℕ) ≤ 1) hle

/-- If 19867 divides n in H2, its exponent is a positive multiple of 32. -/
theorem thirtytwo_dvd_exponent_19867_of_prime_dividing {n : ℕ} {S : Finset ℕ}
    (perf : ByUnitaryProduct n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hgap : ∀ z ∈ S, z ≠ 3967 → 7756 ≤ z)
    (hgap4 : ∀ z ∈ S, z ≠ 3967 → 4 ≤ S.card → 50003 ≤ z)
    (hseed : ∃ z ∈ S, z % 3 = 2)
    (hx : 3967 ∈ S) (h991 : ¬ 991 ∣ n) (h5 : 5 ∣ n) (h19 : 19 ∣ n)
    (hsmall : ∀ q : ℕ, q.Prime → q ∣ n → q < 152 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31)
    (hu : 19867 ∣ n) :
    0 < n.factorization 19867 ∧ 32 ∣ n.factorization 19867 := by
  have forbid (q : ℕ) (hp : q.Prime) (hlt : q < 152)
      (hne : ¬ (q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31)) : ¬ q ∣ n :=
    fun hn => hne (hsmall q hp hn hlt)
  have h23 := forbid 23 (by norm_num) (by decide) (by decide)
  obtain ⟨hpos, hfour⟩ := four_dvd_exponent_19867_of_prime_dividing perf hS hgap h23 h5 h19 hu
  refine ⟨hpos, ?_⟩
  have hn := perf.2.ne'
  have hprod := perf.1
  have hp : Nat.Prime 19867 := by norm_num
  have huS : 19867 ∈ S := (hS _).mpr ⟨hp,by decide,
    (hp.pow_dvd_iff_le_factorization hn).mpr (positive_four_implies_two hpos hfour)⟩
  have hcard : S.card < 4 := by
    by_contra! h
    exact (by decide : ¬ 50003 ≤ 19867) (hgap4 _ huS (by decide) h)
  let Q : ℕ := 77893132850970361
  have hQ : Q.Prime := prime_77893132850970361
  have hQout : Q ∉ S := by
    intro hmem
    obtain ⟨z,hz,hmod⟩ := hseed
    let T : Finset ℕ := {3967, 19867, Q}
    have sub : T ⊆ S := by
      simpa only [T, Finset.insert_subset_iff, Finset.singleton_subset_iff] using
        And.intro hx (And.intro huS hmem)
    have hzT : z ∉ T := by
      simp only [T, Q, Finset.mem_insert, Finset.mem_singleton]
      rintro (rfl | rfl | rfl)
      · exact (by decide : 3967 % 3 ≠ 2) hmod
      · exact (by decide : 19867 % 3 ≠ 2) hmod
      · exact (by decide : 77893132850970361 % 3 ≠ 2) hmod
    have hcT : T.card = 3 := by decide
    have hle := Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨hz,sub⟩)
    rw [Finset.card_insert_of_notMem hzT, hcT] at hle
    exact (Nat.not_le_of_lt hcard) hle
  have force (q : ℕ) [NeZero q] (hq : q.Prime) (hne : q ≠ 2) {k r : ℕ}
      (hr : n.factorization 19867 % k = r) (hc : (19867 : ZMod q)^k = 1)
      (hm : 1 + (19867 : ZMod q)^r = 0) : q ∣ n :=
    forced_factor hn hprod hp hu hq hne (power_residue hr hc hm)
  have h8 : 8 ∣ n.factorization 19867 := by
    by_contra h
    have hQn := force 77893132850970361 hQ (by decide)
      (k:=8) (r:=4) (residue_four_mod_eight hfour h) (by reduce_mod_char) (by reduce_mod_char)
    have heQ := exp_one hn hS hQ (by decide) hQn hQout
    exact h991 (forced_factor hn hprod hQ hQn (by norm_num : Nat.Prime 991)
      (by decide) (by rw [heQ, pow_one]; decide))
  have h16 : 16 ∣ n.factorization 19867 := by
    by_contra h
    exact (forbid 17 (by norm_num) (by decide) (by decide)) (force 17 (by norm_num) (by decide)
      (k:=16) (r:=8) (residue_eight_mod_sixteen h8 h) (by reduce_mod_char) (by reduce_mod_char))
  by_contra h
  have h641 := force 641 (by norm_num) (by decide)
    (k:=32) (r:=16) (residue_sixteen_mod_thirtytwo h16 h) (by reduce_mod_char) (by reduce_mod_char)
  have hout : 641 ∉ S := fun hh => (by decide : ¬ 7756 ≤ 641) (hgap _ hh (by decide))
  have he641 := exp_one hn hS (by norm_num : Nat.Prime 641) (by decide) h641 hout
  exact (forbid 107 (by norm_num) (by decide) (by decide)) (forced_factor hn hprod
    (by norm_num : Nat.Prime 641) h641 (by norm_num : Nat.Prime 107)
    (by decide) (by rw [he641, pow_one]; decide))

/-- With 19867 repeated the weight cap excludes a = 16 modulo 32. -/
theorem divisible64_of_repeated_19867 {n : ℕ} {S : Finset ℕ}
    (perf : ByUnitaryProduct n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hgap : ∀ z ∈ S, z ≠ 3967 → 7756 ≤ z)
    (hsize : ∀ p ∈ S, S.card + 3 ≤ p)
    (hcap : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (hx : 3967 ∈ S) (h3n : 3 ∣ n) (h5n : 5 ∣ n)
    (h16 : 16 ∣ padicValNat 2 n) (h64 : padicValNat 2 n % 64 ≠ 32)
    (hm19867 : 19867 ∈ S) :
    64 ∣ padicValNat 2 n := by
  by_contra hnot
  have hn := perf.2.ne'
  have hprod := perf.1
  have hs {p : ℕ} (hp : p < 7756) (hp' : p ≠ 3967) : p ∉ S :=
    fun hmem => (Nat.not_le_of_lt hp) (hgap p hmem hp')
  have he3 := exp_one hn hS (by norm_num : Nat.Prime 3) (by decide) h3n (hs (by decide) (by decide))
  have he5 := exp_one hn hS (by norm_num : Nat.Prime 5) (by decide) h5n (hs (by decide) (by decide))
  have hp65537 : Nat.Prime 65537 := by norm_num
  have hn65537 := forced_factor hn hprod Nat.prime_two (dvd2_of n hnot) hp65537 (by decide)
    (by rw [Nat.factorization_def n Nat.prime_two]; exact pow16_dvd _ h16 h64 hnot)
  have hm65537 : 65537 ∈ S := (hS 65537).mpr ⟨hp65537, by decide,
    force_squareful hn hprod hp65537 hn65537 (by norm_num : Nat.Prime 5) h5n
      (by decide) he5 (by norm_num : Nat.Prime 3) he3 (by decide) (by decide) (by decide)⟩
  exact exclude_three_weights hsize hcap hx hm19867 hm65537

/-- In H2, if 19867 is present from any source, its exponent is a positive
multiple of 32 and the exponent of 2 is divisible by 64. -/
theorem restrictions_of_19867_dividing {n : ℕ} {S : Finset ℕ}
    (perf : ByUnitaryProduct n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hadm : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hcap : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h19 : 19 ∣ n)
    (hN : ∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z))
    (h16 : 16 ∣ padicValNat 2 n) (h64 : padicValNat 2 n % 64 ≠ 32)
    (hsmall : ∀ q : ℕ, q.Prime → q ∣ n → q < 152 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31)
    (h991 : ¬ 991 ∣ n) (hx : 3967 ∈ S)
    (hgap : ∀ z ∈ S, z ≠ 3967 → 7756 ≤ z ∧
      (3 ≤ S.card → 15292 ≤ z) ∧ (4 ≤ S.card → 50003 ≤ z))
    (hu : 19867 ∣ n) :
    64 ∣ padicValNat 2 n ∧ 0 < n.factorization 19867 ∧ 32 ∣ n.factorization 19867 := by
  obtain ⟨z, hz, _, hzm⟩ := (hN S (by intro p hp; exact hp)
    (fun p hp => ⟨((hS p).mp hp).1, hadm p hp⟩) hcap).1
  have gap := fun p hp h => (hgap p hp h).1
  obtain ⟨hpos, hmultiple⟩ := thirtytwo_dvd_exponent_19867_of_prime_dividing perf hS gap
    (fun p hp h => (hgap p hp h).2.2) ⟨z, hz, hzm⟩ hx h991 h5 h19 hsmall hu
  have pm : Nat.Prime 19867 := by norm_num
  have huS : 19867 ∈ S := (hS _).mpr ⟨pm, by decide, (pm.pow_dvd_iff_le_factorization perf.2.ne').mpr
    (positive_four_implies_two hpos ((by decide : 4 ∣ 32).trans hmultiple))⟩
  exact ⟨divisible64_of_repeated_19867 perf hS gap (fun p hp => (hadm p hp).2)
    hcap hx h3 h5 h16 h64 huS, hpos, hmultiple⟩

/-- The witness 619 also occurs in the neighboring 3967-in-S reduction.
Here uniqueness of the 31 supplier rules out exponent multiples of three directly. -/
theorem three_not_dvd_3967 {n : ℕ} {S : Finset ℕ} (hn : n ≠ 0)
    (hprod : ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) = 2 * n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (hgap : ∀ q ∈ S, q ≠ 3967 → 7756 ≤ q) (hx : 3967 ∣ n)
    (ho : Odd (n.factorization 3967))
    (hunique : ∀ q ∈ n.primeFactors, q ≠ 3967 → ¬ 31 ∣ 1 + q ^ n.factorization q) :
    ¬ 3 ∣ n.factorization 3967 := by
  rintro ⟨k, hk⟩
  have hodd : Odd k := (Nat.odd_mul.mp (hk ▸ ho)).2
  have base := Odd.nat_add_dvd_pow_add_pow (3967 ^ 3) 1 hodd
  rw [one_pow, ← pow_mul, ← hk] at base
  have h619p : Nat.Prime 619 := by norm_num
  have hfactor : 619 ∣ 1 + 3967 ^ n.factorization 3967 := by
    rw [add_comm]
    exact (by decide : 619 ∣ 3967 ^ 3 + 1).trans base
  have h619 := forced_factor hn hprod (by norm_num : Nat.Prime 3967) hx
    h619p (by decide) hfactor
  have hnot : 619 ∉ S := fun h => (by decide : ¬ 7756 ≤ 619) (hgap _ h (by decide))
  have he := exp_one hn hS h619p (by decide) h619 hnot
  exact hunique 619 (Nat.mem_primeFactors.mpr ⟨h619p,h619,hn⟩) (by decide)
    (by rw [he,pow_one]; decide)

private theorem sept_prime_619 : Nat.Prime 619 := by
  apply certify_prime (a := 2) [(2, 1), (3, 1), (103, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

private theorem sept_prime_661 : Nat.Prime 661 := by
  apply certify_prime (a := 2) [(2, 2), (3, 1), (5, 1), (11, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

private theorem sept_prime_3631 : Nat.Prime 3631 := by
  apply certify_prime (a := 15) [(2, 1), (3, 1), (5, 1), (11, 2)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

private theorem sept_prime_3967 : Nat.Prime 3967 := by
  apply certify_prime (a := 6) [(2, 1), (3, 1), (661, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact sept_prime_661
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

private theorem sept_prime_5247019 : Nat.Prime 5247019 := by
  apply certify_prime (a := 10) [(2, 1), (3, 4), (7, 2), (661, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact sept_prime_661
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

private theorem sept_prime_3896401840682879646343 : Nat.Prime 3896401840682879646343 := by
  apply certify_prime (a := 5) [(2, 1), (3, 2), (7, 1), (619, 1), (661, 1), (3631, 1), (3967, 1), (5247019, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact sept_prime_619
    · exact sept_prime_661
    · exact sept_prime_3631
    · exact sept_prime_3967
    · exact sept_prime_5247019
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

private theorem residue_seven {e : ℕ} (ho : Odd e) (hd : 7 ∣ e) : e % 14 = 7 := by
  have h := Nat.odd_iff.mp ho
  omega

private theorem odd_residue_two {e : ℕ} (h : ¬ e % 2 = 0) : e % 2 = 1 := by omega

private theorem positive_even_repeats {e : ℕ} (h0 : 0 < e) (hE : Even e) : 2 ≤ e := by
  obtain ⟨k,hk⟩ := hE
  omega

set_option maxRecDepth 10000 in
/-- A factor forced by 7 dividing the odd exponent at 3967 must repeat with even exponent.
It is different from the required prime that is 2 modulo 3. -/
theorem repeated_prime_of_seven {n : ℕ} {S : Finset ℕ}
    (perf : ByUnitaryProduct n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hx : 3967 ∈ S) (hgap : ∀ z ∈ S, z ≠ 3967 → 7756 ≤ z)
    (hseed : ∃ z ∈ S, z % 3 = 2)
    (hsmall : ∀ q : ℕ, q.Prime → q ∣ n → q < 152 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31)
    (ho : Odd (n.factorization 3967)) (hd : 7 ∣ n.factorization 3967) :
    0 < n.factorization 3896401840682879646343 ∧
    Even (n.factorization 3896401840682879646343) ∧
    3896401840682879646343 ∈ S ∧ 3 ≤ S.card := by
  let R : ℕ := 3896401840682879646343
  have hp : Nat.Prime R := sept_prime_3896401840682879646343
  have hn := perf.2.ne'
  have hxdiv := (dvd_pow_self 3967 (by decide : 2 ≠ 0)).trans ((hS _).mp hx).2.2
  have h7 : n.factorization 3967 % 14 = 7 := residue_seven ho hd
  have hfactor : R ∣ 1 + 3967 ^ n.factorization 3967 :=
    power_residue (b:=3967) (p:=3896401840682879646343) h7
      (by reduce_mod_char) (by reduce_mod_char)
  have hRn := forced_factor hn perf.1 (by norm_num : Nat.Prime 3967) hxdiv hp (by decide) hfactor
  have hpos := hp.factorization_pos_of_dvd hn hRn
  have h47 : ¬ 47 ∣ n := fun h =>
    (by decide : ¬ (47 = 2 ∨ 47 = 3 ∨ 47 = 5 ∨ 47 = 7 ∨ 47 = 19 ∨ 47 = 31))
      (hsmall 47 (by norm_num) h (by decide))
  have heven : Even (n.factorization R) := by
    apply Nat.even_iff.mpr
    by_contra h
    have hodd : n.factorization R % 2 = 1 := odd_residue_two h
    have h1973div : 1973 ∣ 1 + R ^ n.factorization R := by
      apply power_residue (k:=2) (r:=1) hodd
      · dsimp [R]; reduce_mod_char
      · dsimp [R]; reduce_mod_char
    have h1973n := forced_factor hn perf.1 hp hRn (by norm_num : Nat.Prime 1973) (by decide) h1973div
    have hout : 1973 ∉ S := fun hh => (by decide : ¬ (7756 ≤ 1973)) (hgap _ hh (by decide))
    have h1 := exp_one hn hS (by norm_num : Nat.Prime 1973) (by decide) h1973n hout
    exact h47 (forced_factor hn perf.1 (by norm_num : Nat.Prime 1973) h1973n (by norm_num : Nat.Prime 47)
      (by decide) (by rw [h1, pow_one]; decide))
  have hm : R ∈ S := (hS _).mpr ⟨hp,by decide,(hp.pow_dvd_iff_le_factorization hn).mpr (positive_even_repeats hpos heven)⟩
  refine ⟨hpos, heven, hm, ?_⟩
  obtain ⟨z,hz, hmod⟩ := hseed
  have hnot : z ∉ ({3967, R} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl | rfl)
    · exact (by decide : 3967 % 3 ≠ 2) hmod
    · exact (by decide : 3896401840682879646343 % 3 ≠ 2) hmod
  have sub : ({3967, R} : Finset ℕ) ⊆ S := by
    simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using And.intro hx hm
  have hle := Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨hz,sub⟩)
  rw [Finset.card_insert_of_notMem hnot, show ({3967, R} : Finset ℕ).card = 2 by decide] at hle
  exact hle

/-- A surviving branch with 19867 repeated cannot also have 7 dividing the exponent at 3967. -/
theorem seven_not_dvd_of_repeated_19867 {n : ℕ} {S : Finset ℕ}
    (perf : ByUnitaryProduct n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hx : 3967 ∈ S) (h19867 : 19867 ∈ S)
    (hgap : ∀ z ∈ S, z ≠ 3967 → 7756 ≤ z)
    (hgap4 : ∀ z ∈ S, z ≠ 3967 → 4 ≤ S.card → 50003 ≤ z)
    (hseed : ∃ z ∈ S, z % 3 = 2)
    (hsmall : ∀ q : ℕ, q.Prime → q ∣ n → q < 152 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31)
    (ho : Odd (n.factorization 3967)) : ¬ 7 ∣ n.factorization 3967 := by
  intro hd
  let R : ℕ := 3896401840682879646343
  have hR : R ∈ S := (repeated_prime_of_seven perf hS hx hgap hseed hsmall ho hd).2.2.1
  obtain ⟨z,hz,hmod⟩ := hseed
  let T : Finset ℕ := {3967, 19867, R}
  have hsub : T ⊆ S := by
    simpa only [T, Finset.insert_subset_iff, Finset.singleton_subset_iff] using
      And.intro hx (And.intro h19867 hR)
  have hnT : z ∉ T := by
    simp only [T, Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl | rfl | rfl)
    · exact (by decide : 3967 % 3 ≠ 2) hmod
    · exact (by decide : 19867 % 3 ≠ 2) hmod
    · exact (by decide : 3896401840682879646343 % 3 ≠ 2) hmod
  have hle := Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨hz,hsub⟩)
  rw [Finset.card_insert_of_notMem hnT, show T.card = 3 by decide] at hle
  exact (by decide : ¬ 50003 ≤ 19867) (hgap4 _ h19867 (by decide) hle)

/-- A prime congruent to 3 modulo 4 cannot divide an even power plus one. -/
private theorem zero_at_even_power {p b k : ℕ} (hp : p.Prime) (hp4 : p % 4 = 3)
    (hk : Even k) : (1 + b ^ k).factorization p = 0 := by
  apply Nat.factorization_eq_zero_of_not_dvd
  intro h
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨s, rfl⟩ := hk
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr h
  push_cast at hz
  rw [pow_add] at hz
  have hs : ((b : ZMod p) ^ s)^2 = -1 := by
    rw [pow_two]
    exact eq_neg_of_add_eq_zero_right hz
  exact ZMod.mod_four_ne_three_of_sq_eq_neg_one hs hp4

/-- Split the prime valuation of the unitary product into the distinguished factor
and the contributions of primes of exponent one. All other exponents are even. -/
theorem unitary_supplier_balance {n p x : ℕ} (hn : n ≠ 0)
    (hprod : ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) = 2 * n)
    (hp : p.Prime) (hp4 : p % 4 = 3)
    (hx : x ∈ n.primeFactors) (hx1 : n.factorization x ≠ 1)
    (hrest : ∀ q ∈ n.primeFactors, q ≠ x →
      ¬ (q ≠ 2 ∧ n.factorization q = 1) → Even (n.factorization q)) :
    n.factorization p = (1 + x ^ n.factorization x).factorization p +
      ∑ q ∈ n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1),
        (1 + q).factorization p := by
  have h2p : ¬ p ∣ 2 := by
    intro h
    have he := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h
    subst p
    exact (by decide : ¬ (2 % 4 = 3)) hp4
  have hall := congrArg (fun a : ℕ => a.factorization p) hprod
  change (∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q)).factorization p = _ at hall
  rw [Nat.factorization_prod (fun q _ => by omega), Finsupp.finsetSum_apply,
    Nat.factorization_mul (by decide) hn, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd h2p, zero_add] at hall
  rw [← hall, Finset.sum_filter]
  calc
    _ = ∑ q ∈ n.primeFactors,
        ((if q = x then (1 + x ^ n.factorization x).factorization p else 0) +
        (if q ≠ 2 ∧ n.factorization q = 1 then (1 + q).factorization p else 0)) := by
      apply Finset.sum_congr rfl
      intro q hq
      by_cases hqx : q = x
      · subst q
        simp [hx1]
      · by_cases hs : q ≠ 2 ∧ n.factorization q = 1
        · simp [hqx, hs.1, hs.2]
        · simp [hqx, hs, zero_at_even_power hp hp4 (hrest q hq hqx hs)]
    _ = _ := by rw [Finset.sum_add_distrib]; simp [hx]

/-- Whenever 19867 occurs to a positive even exponent in this branch, it and
the mod-three seed exhaust the repeated odd primes other than 3967. -/
private theorem suppliers_else_even {n : ℕ} {S : Finset ℕ} (hn : n ≠ 0)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hx : 3967 ∈ S)
    (hgap4 : ∀ q ∈ S, q ≠ 3967 → 4 ≤ S.card → 50003 ≤ q)
    (hseed : ∃ z ∈ S, z % 3 = 2 ∧ Even (n.factorization z))
    (ha : 16 ∣ padicValNat 2 n)
    (hf : 0 < n.factorization 19867) (hfeven : Even (n.factorization 19867)) :
    ∀ q ∈ n.primeFactors, q ≠ 3967 →
      ¬ (q ≠ 2 ∧ n.factorization q = 1) → Even (n.factorization q) := by
  have hp : Nat.Prime 19867 := by norm_num
  have htwo : 2 ≤ n.factorization 19867 :=
    (show ∀ f : ℕ, 0 < f → 2 ∣ f → 2 ≤ f by omega) _ hf hfeven.two_dvd
  have hpS : 19867 ∈ S := (hS _).mpr ⟨hp, by decide,
    (hp.pow_dvd_iff_le_factorization hn).mpr htwo⟩
  have hcap : S.card ≤ 3 := by
    by_contra! h
    exact (by decide : ¬ 50003 ≤ 19867) (hgap4 _ hpS (by decide) h)
  obtain ⟨z, hz, hz3, hze⟩ := hseed
  have hzx : z ≠ 3967 := fun h => (by decide : ¬ (3967 % 3 = 2)) (h ▸ hz3)
  have hzp : z ≠ 19867 := fun h => (by decide : ¬ (19867 % 3 = 2)) (h ▸ hz3)
  have hsub : ({z, 19867, 3967} : Finset ℕ) ⊆ S := by
    simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using
      And.intro hz (And.intro hpS hx)
  have hc : ({z, 19867, 3967} : Finset ℕ).card = 3 := by simp [hzx,hzp]
  have heq := Finset.eq_of_subset_of_card_le hsub (hc ▸ hcap)
  intro q hq hqx hs
  by_cases hq2 : q = 2
  · subst q
    rw [Nat.factorization_def n Nat.prime_two]
    exact even_iff_two_dvd.mpr (dvd_trans (by decide : 2 ∣ 16) ha)
  have he1 : n.factorization q ≠ 1 := fun h => hs ⟨hq2,h⟩
  have hqP := Nat.prime_of_mem_primeFactors hq
  have hpos := hqP.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hq)
  have hsq := (hqP.pow_dvd_iff_le_factorization hn).mpr
    ((show ∀ f : ℕ, 0 < f → f ≠ 1 → 2 ≤ f by omega) _ hpos he1)
  have hqS := (hS q).mpr ⟨hqP,hq2,hsq⟩
  rw [← heq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hqS
  rcases hqS with rfl | rfl | hbad
  · exact hze
  · exact hfeven
  · exact (hqx hbad).elim

/-- The odd repeated-3967 branch has simultaneous exact balances for the
two primes 3967 and 19867, when 3967 supplies no factor of 19867. -/
theorem surviving_supplier_balances {n : ℕ} {S : Finset ℕ} (hn : n ≠ 0)
    (hprod : ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) = 2 * n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hx : 3967 ∈ S)
    (hgap4 : ∀ q ∈ S, q ≠ 3967 → 4 ≤ S.card → 50003 ≤ q)
    (hseed : ∃ z ∈ S, z % 3 = 2 ∧ Even (n.factorization z))
    (ha : 16 ∣ padicValNat 2 n)
    (hf : 0 < n.factorization 19867) (hfeven : Even (n.factorization 19867))
    (hno19867 : ¬ 19867 ∣ 1 + 3967 ^ n.factorization 3967) :
    (n.factorization 19867 =
      ∑ q ∈ n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1),
        (1 + q).factorization 19867) ∧
    (n.factorization 3967 =
      ∑ q ∈ n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1),
        (1 + q).factorization 3967) := by
  have hh := (hS _).mp hx
  have hxdvd := (dvd_pow_self 3967 (by decide : 2 ≠ 0)).trans hh.2.2
  have hxm := Nat.mem_primeFactors.mpr ⟨hh.1, hxdvd, hn⟩
  have hge := (hh.1.pow_dvd_iff_le_factorization hn).mp hh.2.2
  have hx1 : n.factorization 3967 ≠ 1 := fun h => (by decide : ¬ 2 ≤ 1) (h ▸ hge)
  have hr := suppliers_else_even hn hS hx hgap4 hseed ha hf hfeven
  have b := unitary_supplier_balance hn hprod (by norm_num : Nat.Prime 19867) (by decide)
    hxm hx1 hr
  rw [Nat.factorization_eq_zero_of_not_dvd hno19867, zero_add] at b
  refine ⟨b, ?_⟩
  have c := unitary_supplier_balance hn hprod hh.1 (by decide) hxm hx1 hr
  have hdiv : 3967 ∣ 3967 ^ n.factorization 3967 :=
    dvd_pow_self 3967 (by exact Nat.ne_of_gt ((by decide : 0 < 2).trans_le hge))
  have hno : ¬ 3967 ∣ 1 + 3967 ^ n.factorization 3967 := by
    intro h
    exact (by decide : ¬ 3967 ∣ 1) ((Nat.dvd_add_iff_left hdiv).mpr h)
  simpa only [Nat.factorization_eq_zero_of_not_dvd hno, zero_add] using c

/-- If the factor at 3967 supplies a factor of 19867, its exponent is divisible by 43. -/
theorem divisor43_of_supply {e : ℕ} (h : 19867 ∣ 1 + 3967^e) : 43 ∣ e := by
  let : Fact (Nat.Prime 43) := ⟨by norm_num⟩
  let u : ZMod 19867 := (3967 : ZMod 19867)^2
  have horder : orderOf u = 43 := orderOf_eq_prime
    (by change ((3967 : ZMod 19867)^2)^43 = 1; reduce_mod_char)
    (by change (3967 : ZMod 19867)^2 ≠ 1; reduce_mod_char; decide)
  have hzero := (ZMod.natCast_eq_zero_iff _ _).mpr h
  push_cast at hzero
  have hneg : (3967 : ZMod 19867)^e = -1 := by
    apply eq_neg_of_add_eq_zero_right
    exact hzero
  have hu : u ^ e = 1 := by
    change ((3967 : ZMod 19867)^2)^e = 1
    rw [← pow_mul, Nat.mul_comm, pow_mul, hneg]
    norm_num
  have hd := orderOf_dvd_of_pow_eq_one hu
  rw [horder] at hd
  exact hd

/-- A total valuation of at least 32 requires 32 distinct suppliers unless a
single successor contains the square of 19867. Every q in U is an odd prime. -/
theorem supplier_size_alternative {U : Finset ℕ}
    (hodd : ∀ q ∈ U, Odd q)
    (h32 : 32 ≤ ∑ q ∈ U, (1 + q).factorization 19867) :
    32 ≤ (U.filter (fun q => 19867 ∣ 1 + q)).card ∨
      ∃ q ∈ U, 19867^2 ∣ 1 + q ∧ 789395377 ≤ q := by
  by_cases hex : ∃ q ∈ U, 19867^2 ∣ 1 + q
  · right
    obtain ⟨q,hq,hsq⟩ := hex
    have htwo : 2 ∣ 1 + q := by
      exact even_iff_two_dvd.mp ((by decide : Odd (1 : ℕ)).add_odd (hodd q hq))
    have hboth : 2 * 19867^2 ∣ 1 + q :=
      (by decide : Nat.Coprime 2 (19867^2)).mul_dvd_of_dvd_of_dvd htwo hsq
    have hle := Nat.le_of_dvd (Nat.zero_lt_succ q) (by simpa [Nat.add_comm] using hboth : 2 * 19867^2 ∣ q + 1)
    have hnum : 789395377 + 1 ≤ q + 1 := (by decide : 789395377 + 1 = 2 * 19867 ^ 2) ▸ hle
    exact ⟨q,hq,hsq,Nat.le_of_succ_le_succ hnum⟩
  left
  have hp : Nat.Prime 19867 := by norm_num
  calc
    32 ≤ ∑ q ∈ U, (1 + q).factorization 19867 := h32
    _ ≤ ∑ q ∈ U, (if 19867 ∣ 1 + q then 1 else 0) := by
      apply Finset.sum_le_sum
      intro q hq
      by_cases hd : 19867 ∣ 1 + q
      · rw [if_pos hd]
        have hlt : ¬ 2 ≤ (1 + q).factorization 19867 := fun h =>
          hex ⟨q,hq,(hp.pow_dvd_iff_le_factorization (Nat.add_pos_left (by decide : 0 < 1) _).ne').mpr h⟩
        exact Nat.le_of_lt_succ (Nat.lt_of_not_ge hlt)
      · rw [if_neg hd, Nat.factorization_eq_zero_of_not_dvd hd]
    _ = (U.filter (fun q => 19867 ∣ 1 + q)).card := by
      rw [← Finset.sum_filter]
      simp

private theorem small_odd_exponent {e : ℕ} (h3 : 3 ≤ e) (ho : Odd e)
    (h3' : ¬ 3 ∣ e) (h5 : ¬ 5 ∣ e) (h7 : ¬ 7 ∣ e) (h11 : ¬ 11 ∣ e)
    (h13 : ¬ 13 ∣ e) (h17 : ¬ 17 ∣ e) (h19 : ¬ 19 ∣ e) (h23 : ¬ 23 ∣ e)
    (h29 : ¬ 29 ∣ e) (h31 : ¬ 31 ∣ e) : 37 ≤ e := by
  by_contra! h
  have sieve : ∀ j : Fin 37, 3 ≤ j.val → j.val % 2 = 1 →
      3 ∣ j.val ∨ 5 ∣ j.val ∨ 7 ∣ j.val ∨ 11 ∣ j.val ∨ 13 ∣ j.val ∨
      17 ∣ j.val ∨ 19 ∣ j.val ∨ 23 ∣ j.val ∨ 29 ∣ j.val ∨ 31 ∣ j.val := by decide
  rcases sieve ⟨e,h⟩ h3 (Nat.odd_iff.mp ho) with h | h | h | h | h | h | h | h | h | h
  · exact h3' h
  · exact h5 h
  · exact h7 h
  · exact h11 h
  · exact h13 h
  · exact h17 h
  · exact h19 h
  · exact h23 h
  · exact h29 h
  · exact h31 h

/-- The 43 case is empty. If 19867 occurs from another source, all its
copies come from successors of simple odd primes, and there are at least
32 such copies. The disjunction states exactly what concentration of
those copies implies for the number or the size of the suppliers. -/
theorem h2_supply {n : ℕ} {S : Finset ℕ}
    (perf : ByUnitaryProduct n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hadm : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hcap : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h19 : 19 ∣ n)
    (hN : ∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z))
    (h16 : 16 ∣ padicValNat 2 n) (h64 : padicValNat 2 n % 64 ≠ 32)
    (hsmall : ∀ q : ℕ, q.Prime → q ∣ n → q < 152 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31)
    (h991 : ¬ 991 ∣ n) (ho : Odd (n.factorization 3967))
    (hx : 3967 ∈ S) (hcard : S.card ≤ 4)
    (hgap : ∀ z ∈ S, z ≠ 3967 → 7756 ≤ z ∧
      (3 ≤ S.card → 15292 ≤ z) ∧ (4 ≤ S.card → 50003 ≤ z))
    (h31e : ¬ 31 ∣ n.factorization 3967)
    (hprior : ∀ d ∈ ({5,11,13,23,29,41,53} : Finset ℕ), ¬ d ∣ n.factorization 3967)
    (huniq : ∀ q ∈ n.primeFactors, q ≠ 3967 → ¬ 31 ∣ 1 + q ^ n.factorization q)
    (h3e : 3 ≤ n.factorization 3967)
    (hprior2 : ∀ d ∈ ({17,47,137,173,193,233,281,443,491} : Finset ℕ), ¬ d ∣ n.factorization 3967) :
    let e := n.factorization 3967
    let f := n.factorization 19867
    let U := n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)
    (¬ 43 ∣ e) ∧ (¬ 19867 ∣ 1 + 3967 ^ e) ∧
      (19867 ∣ n → 64 ∣ padicValNat 2 n ∧ 32 ∣ f ∧ 32 ≤ f ∧
        (¬ 7 ∣ e) ∧ 37 ≤ e ∧ f = ∑ q ∈ U, (1+q).factorization 19867 ∧
        e = ∑ q ∈ U, (1+q).factorization 3967 ∧
        (32 ≤ (U.filter (fun q => 19867 ∣ 1+q)).card ∨
          ∃ q ∈ U, 19867^2 ∣ 1+q ∧ 789395377 ≤ q)) := by
  dsimp only
  have hn := perf.2.ne'
  have h43 := exponent_3967_not_divisible_by_43 perf hS hadm hcap hN h16 hsmall hx hgap ho
  have hno : ¬ 19867 ∣ 1 + 3967 ^ n.factorization 3967 := fun h => h43 (divisor43_of_supply h)
  refine ⟨h43,hno,?_⟩
  intro hu
  obtain ⟨ha,hf,h32⟩ := restrictions_of_19867_dividing perf hS hadm hcap h3 h5 h19 hN
    h16 h64 hsmall h991 hx hgap hu
  have ge32 := Nat.le_of_dvd hf h32
  have hP : 19867 ∈ S := (hS _).mpr ⟨by norm_num,by decide,
    ((by norm_num : Nat.Prime 19867).pow_dvd_iff_le_factorization hn).mpr ((by decide : 2 ≤ 32).trans ge32)⟩
  have seed := hN S (fun _ h => h) (fun p hp => ⟨((hS p).mp hp).1, hadm _ hp⟩) hcap
  obtain ⟨z,hz,hzd,hzm⟩ := seed.1
  have gap := fun q hq hne => (hgap q hq hne).1
  have gap4 := fun q hq hne => (hgap q hq hne).2.2
  have h7e := seven_not_dvd_of_repeated_19867 perf hS hx hP gap gap4 ⟨z,hz,hzm⟩ hsmall ho
  have hxdiv := (dvd_pow_self 3967 (by decide : 2 ≠ 0)).trans ((hS _).mp hx).2.2
  have excl3 := three_not_dvd_3967 hn perf.1 hS gap hxdiv ho huniq
  have excl19 := nineteen_not_dvd perf hS (fun p hp => (hadm p hp).1) hcard seed.1 hx h3 h5 hsmall h16 ho
  have ge37 := small_odd_exponent h3e ho excl3 (hprior 5 (by decide)) h7e
    (hprior 11 (by decide)) (hprior 13 (by decide)) (hprior2 17 (by decide))
    excl19 (hprior 23 (by decide)) (hprior 29 (by decide)) h31e
  obtain ⟨bf,be⟩ := surviving_supplier_balances hn perf.1 hS hx gap4 ⟨z,hz,hzm,seed.2 z hz hzm⟩ h16
    hf (even_iff_two_dvd.mpr ((by decide : 2 ∣ 32).trans h32)) hno
  refine ⟨ha,h32,ge32,h7e,ge37,bf,be,supplier_size_alternative ?_ (bf ▸ ge32)⟩
  intro q hq
  obtain ⟨hm, hne, _⟩ := Finset.mem_filter.mp hq
  exact (Nat.prime_of_mem_primeFactors hm).odd_of_ne_two hne

private lemma prime_274177 : Nat.Prime 274177 := by
  apply certify_prime (a := 5) [(2, 8), (3, 2), (7, 1), (17, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

private lemma prime_137089 : Nat.Prime 137089 := by
  apply certify_prime (a := 11) [(2, 7), (3, 2), (7, 1), (17, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

/-- In this branch the two fixed repeated primes and a 2-mod-3 seed
exhaust the set of repeated odd primes. -/
theorem repeated_support_eq {S : Finset ℕ} {z : ℕ}
    (hx : 3967 ∈ S) (hP : 19867 ∈ S) (hz : z ∈ S) (hm : z % 3 = 2)
    (hgap4 : ∀ q ∈ S, q ≠ 3967 → 4 ≤ S.card → 50003 ≤ q) :
    S = {z,19867,3967} := by
  have hc : S.card ≤ 3 := by
    by_contra! h
    exact (by decide : ¬ 50003 ≤ 19867) (hgap4 _ hP (by decide) h)
  have hz1 : z ≠ 3967 := fun h => (by decide : ¬ 3967 % 3 = 2) (h ▸ hm)
  have hz2 : z ≠ 19867 := fun h => (by decide : ¬ 19867 % 3 = 2) (h ▸ hm)
  have sub : ({z,19867,3967} : Finset ℕ) ⊆ S := by
    simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using
      And.intro hz (And.intro hP hx)
  have hc' : ({z,19867,3967} : Finset ℕ).card = 3 := by simp [hz1,hz2]
  exact (Finset.eq_of_subset_of_card_le sub (hc' ▸ hc)).symm

private theorem layer64_residue {a : ℕ} (hd : 64 ∣ a) (hn : ¬ 128 ∣ a) :
    a % 128 = 64 := by omega

/-- Transfer the 274177 → 137089 obstruction from the neighboring Fermat-number
sieve to the three-prime support of the 19867-present branch. -/
theorem divisible128_of_repeated_19867 {n : ℕ} {S : Finset ℕ}
    (perf : ByUnitaryProduct n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n)
    (hx : 3967 ∈ S) (hP : 19867 ∈ S)
    (hseed : ∃ z ∈ S, z % 3 = 2)
    (hgap : ∀ q ∈ S, q ≠ 3967 → 7756 ≤ q)
    (hgap4 : ∀ q ∈ S, q ≠ 3967 → 4 ≤ S.card → 50003 ≤ q)
    (h5 : 5 ∣ n) (h19 : 19 ∣ n)
    (ha : 64 ∣ padicValNat 2 n) : 128 ∣ padicValNat 2 n := by
  by_contra hnot
  obtain ⟨z,hz,hmod⟩ := hseed
  have heq := repeated_support_eq hx hP hz hmod hgap4
  have miss (q : ℕ) (h1 : q ≠ 19867) (h2 : q ≠ 3967) (h3 : q % 3 ≠ 2) : q ∉ S := by
    rw [heq]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl | he | he)
    · exact h3 hmod
    · exact h1 he
    · exact h2 he
  have hn := perf.2.ne'
  have h2n : 2 ∣ n := by
    by_contra hu
    have hzero := Nat.factorization_eq_zero_of_not_dvd hu
    rw [Nat.factorization_def n Nat.prime_two] at hzero
    exact hnot (hzero ▸ dvd_zero _)
  have hpow : 274177 ∣ 1 + 2 ^ n.factorization 2 := by
    rw [Nat.factorization_def n Nat.prime_two]
    exact power_residue (b:=2) (p:=274177) (layer64_residue ha hnot)
      (by reduce_mod_char) (by reduce_mod_char)
  have h274 := forced_factor hn perf.1 Nat.prime_two h2n prime_274177 (by decide) hpow
  have he274 := exp_one hn hS prime_274177 (by decide) h274 (miss _ (by decide) (by decide) (by decide))
  have h137 := forced_factor hn perf.1 prime_274177 h274 prime_137089 (by decide)
    (by rw [he274,pow_one]; decide)
  have h19s := exp_one hn hS (by decide : Nat.Prime 19) (by decide) h19
    (fun hs => (by decide : ¬ 7756 ≤ 19) (hgap _ hs (by decide)))
  have h5s := exp_one hn hS (by decide : Nat.Prime 5) (by decide) h5
    (fun hs => (by decide : ¬ 7756 ≤ 5) (hgap _ hs (by decide)))
  have hsq := force_squareful hn perf.1 prime_137089 h137 (by decide : Nat.Prime 19) h19
    (by decide) h19s (by decide : Nat.Prime 5) h5s (by decide) (by decide) (by decide)
  exact miss _ (by decide) (by decide) (by decide)
    ((hS _).mpr ⟨prime_137089,by decide,hsq⟩)

theorem divisible128_of_19867_dividing {n : ℕ} {S : Finset ℕ}
    (perf : ByUnitaryProduct n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hadm : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hcap : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h19 : 19 ∣ n)
    (hN : ∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z))
    (h16 : 16 ∣ padicValNat 2 n) (h64 : padicValNat 2 n % 64 ≠ 32)
    (hsmall : ∀ q : ℕ, q.Prime → q ∣ n → q < 152 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31)
    (h991 : ¬ 991 ∣ n) (hx : 3967 ∈ S)
    (hgap : ∀ z ∈ S, z ≠ 3967 → 7756 ≤ z ∧
      (3 ≤ S.card → 15292 ≤ z) ∧ (4 ≤ S.card → 50003 ≤ z))
    (hu : 19867 ∣ n) :
    128 ∣ padicValNat 2 n := by
  obtain ⟨ha,hpos,h32⟩ := restrictions_of_19867_dividing perf hS hadm hcap h3 h5 h19 hN h16 h64 hsmall h991 hx hgap hu
  have pS : 19867 ∈ S := (hS _).mpr ⟨by norm_num, by decide,
    ((by norm_num : Nat.Prime 19867).pow_dvd_iff_le_factorization perf.2.ne').mpr
      ((by decide : 2 ≤ 32).trans (Nat.le_of_dvd hpos h32))⟩
  obtain ⟨z,hz,_,hm⟩ := (hN S (fun _ h => h) (fun q hq => ⟨((hS q).mp hq).1,hadm _ hq⟩) hcap).1
  exact divisible128_of_repeated_19867 perf hS hx pS ⟨z,hz,hm⟩
    (fun q hq hne => (hgap _ hq hne).1) (fun q hq hne => (hgap _ hq hne).2.2) h5 h19 ha


private theorem seed_prime_one_mod_256 {q a : ℕ}
    (hp : q.Prime) (hq : 2 < q) (ha : 128 ∣ a) (hseed : q ∣ 2 ^ a + 1) :
    256 ∣ q - 1 := by
  by_contra h256
  have exclude (b t : ℕ) (hf : q - 1 = b * t)
      (ht : Odd t) (hb : b ∣ a) : False :=
    seed_exclude_of_odd_cofactor hp hq hf ht hb hseed
  by_cases h128 : 128 ∣ q - 1
  · exact exclude 128 ((q - 1) / 128) (by omega) (Nat.odd_iff.mpr (by omega)) (by omega)
  by_cases h64 : 64 ∣ q - 1
  · exact exclude 64 ((q - 1) / 64) (by omega) (Nat.odd_iff.mpr (by omega)) (by omega)
  by_cases h32 : 32 ∣ q - 1
  · exact exclude 32 ((q - 1) / 32) (by omega) (Nat.odd_iff.mpr (by omega)) (by omega)
  by_cases h16 : 16 ∣ q - 1
  · exact exclude 16 ((q - 1) / 16) (by omega) (Nat.odd_iff.mpr (by omega)) (by omega)
  by_cases h8 : 8 ∣ q - 1
  · exact exclude 8 ((q - 1) / 8) (by omega) (Nat.odd_iff.mpr (by omega)) (by omega)
  by_cases h4 : 4 ∣ q - 1
  · exact exclude 4 ((q - 1) / 4) (by omega) (Nat.odd_iff.mpr (by omega)) (by omega)
  by_cases h2 : 2 ∣ q - 1
  · exact exclude 2 ((q - 1) / 2) (by omega) (Nat.odd_iff.mpr (by omega)) (by omega)
  exact exclude 1 (q - 1) (by simp) (Nat.odd_iff.mpr (by omega)) (one_dvd a)

theorem seed_lower_weight {S : Finset ℕ} {z : ℕ}
    (hx : 3967 ∈ S) (hP : 19867 ∈ S) (hz : z ∈ S) (hm : z % 3 = 2)
    (h128 : 128 ≤ z)
    (hgap4 : ∀ q ∈ S, q ≠ 3967 → 4 ≤ S.card → 50003 ≤ q)
    (hcap : ∏ p ∈ S, (((p : ℚ)+1) / ((p : ℚ)-2-(S.card:ℚ))) ≤ 2101/2097) :
    66382 ≤ z := by
  have hz1 : z ≠ 3967 := fun h => (by decide : ¬ 3967 % 3 = 2) (h ▸ hm)
  have hz2 : z ≠ 19867 := fun h => (by decide : ¬ 19867 % 3 = 2) (h ▸ hm)
  have heq := repeated_support_eq hx hP hz hm hgap4
  have hc : S.card = 3 := by rw [heq]; simp [hz1,hz2]
  rw [hc,heq,Finset.prod_insert (by simp [hz1,hz2]),
    Finset.prod_insert (by decide),Finset.prod_singleton] at hcap
  norm_num at hcap
  have hlow : (128:ℚ) ≤ z := by exact_mod_cast h128
  have hpos : 0 < (z:ℚ)-2-3 := by linarith
  field_simp [hpos.ne'] at hcap
  by_contra! hsmall
  have hh : (z:ℚ) ≤ 66381 := by exact_mod_cast (show z ≤ 66381 by omega)
  linarith

private theorem seed_round_mod {z : ℕ} (hz : 66382 ≤ z) (hm : z % 3 = 2)
    (h : 256 ∣ z-1) : 67073 ≤ z := by
  obtain ⟨k,hk⟩ := h
  omega

/-- The repeated-prime budget and the Fermat seed condition place the third
repeated prime beyond the first two and control its reciprocal contribution. -/
theorem seed_lower_of_binary128 {S : Finset ℕ} {z a : ℕ}
    (hx : 3967 ∈ S) (hP : 19867 ∈ S) (hz : z ∈ S) (hm : z % 3 = 2)
    (hp : z.Prime) (h128 : 128 ≤ z) (ha : 128 ∣ a) (hseed : z ∣ 2^a+1)
    (hgap4 : ∀ q ∈ S, q ≠ 3967 → 4 ≤ S.card → 50003 ≤ q)
    (hcap : ∏ p ∈ S, (((p : ℚ)+1) / ((p : ℚ)-2-(S.card:ℚ))) ≤ 2101/2097) :
    256 ∣ z-1 ∧ 67073 ≤ z := by
  have hdiv := seed_prime_one_mod_256 hp ((by decide : 2 < 128).trans_le h128) ha hseed
  exact ⟨hdiv, seed_round_mod (seed_lower_weight hx hP hz hm h128 hgap4 hcap) hm hdiv⟩

end Erdos1052H2Supply

end

/-! ## Component `Erdos1052_H2_Support` -/

section

/-! Odd simple primes and the saturated valuations in the 19867-present H2 branch. -/


namespace Erdos1052H2Supply
namespace Support

set_option maxRecDepth 12000 in
def seven : Finset ℕ := {3,5,7,19,31,223,607}

set_option maxRecDepth 12000 in
def simple (n : ℕ) : Finset ℕ :=
  n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)

set_option maxRecDepth 12000 in
theorem mem_simple {n q : ℕ} (hq : q ∈ simple n) :
    q ∈ n.primeFactors ∧ q ≠ 2 ∧ n.factorization q = 1 := Finset.mem_filter.mp hq

set_option maxRecDepth 12000 in
/-- Every odd prime outside the repeated-prime set that divides n is simple. -/
theorem simple_of_dvd {n q : ℕ} {S : Finset ℕ} (hn : n ≠ 0)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hp : q.Prime) (hq : q ≠ 2) (hd : q ∣ n) (hnot : q ∉ S) :
    q ∈ simple n := by
  have u := hp.factorization_pos_of_dvd hn hd
  have v : ¬ 2 ≤ n.factorization q := fun h => hnot ((hS q).mpr
    ⟨hp,hq,(hp.pow_dvd_iff_le_factorization hn).mpr h⟩)
  exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,hd,hn⟩, hq, by omega⟩

set_option maxRecDepth 12000 in
theorem seven_mem {n : ℕ} {S : Finset ℕ} (hn : n ≠ 0)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hgap : ∀ p ∈ S, p ≠ 3967 → 7756 ≤ p)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n)
    (h31 : 31 ∣ n) (h223 : 223 ∣ n) (h607 : 607 ∣ n) :
    seven ⊆ simple n := by
  intro p hp
  have includeSmall (q : ℕ) (hq : q.Prime) (hd : q ∣ n) (hq2 : q ≠ 2)
      (hs : q ≠ 3967) (hb : q < 7756) : q ∈ simple n :=
    simple_of_dvd hn hS hq hq2 hd (fun h => hb.not_ge (hgap q h hs))
  simp only [seven, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals apply includeSmall <;> first | assumption | norm_num

set_option maxRecDepth 12000 in
/-- A simple odd prime can divide p+1 for at most one simple p. -/
theorem source_unique {n c p q : ℕ} (perf : ByUnitaryProduct n)
    (hc : c ∈ simple n) (hp : p ∈ simple n) (hq : q ∈ simple n)
    (hpc : c ∣ p+1) (hqc : c ∣ q+1) : p = q := by
  obtain ⟨hc',hc2,hce⟩ := mem_simple hc
  obtain ⟨hp',hp2,hpe⟩ := mem_simple hp
  obtain ⟨hq',hq2,hqe⟩ := mem_simple hq
  have prime := Nat.prime_of_mem_primeFactors hc'
  have co := (prime.coprime_iff_not_dvd.mpr
    (fun h => hc2 ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp h))).pow_left 2
  by_contra hne
  have sub : ({p,q} : Finset ℕ) ⊆ n.primeFactors :=
    Finset.insert_subset hp' (Finset.singleton_subset_iff.mpr hq')
  have h := Finset.prod_dvd_prod_of_subset _ _ (fun a => 1 + a ^ n.factorization a) sub
  rw [perf.1,Finset.prod_pair hne,hpe,hqe,pow_one,pow_one] at h
  rw [Nat.add_comm 1 p, Nat.add_comm 1 q] at h
  have hs : c^2 ∣ 2*n := by
    simpa only [pow_two, Nat.add_comm 1] using (mul_dvd_mul hpc hqc).trans h
  have := (prime.pow_dvd_iff_le_factorization perf.2.ne').mp (co.dvd_of_dvd_mul_left hs)
  omega

set_option maxRecDepth 12000 in
/-- The 3, 5, 7, and 19 valuations have known simple suppliers.
The 31 valuation comes from 3967, as given in H2. -/
theorem saturated {n : ℕ} (perf : ByUnitaryProduct n) (hs : seven ⊆ simple n)
    (h3967 : n.factorization 3967 ≠ 1)
    (h31 : ∀ q ∈ n.primeFactors, q ≠ 3967 → ¬ 31 ∣ 1 + q ^ n.factorization q)
    {p : ℕ} (hp : p ∈ simple n) (hother : p ∉ seven) :
    ¬ 3 ∣ p+1 ∧ ¬ 5 ∣ p+1 ∧ ¬ 7 ∣ p+1 ∧ ¬ 19 ∣ p+1 ∧ ¬ 31 ∣ p+1 := by
  have excl (c q : ℕ) (hc : c ∈ seven) (hq : q ∈ seven) (hd : c ∣ q+1) : ¬ c ∣ p+1 := by
    intro h
    exact hother (source_unique perf (hs hc) hp (hs hq) h hd ▸ hq)
  refine ⟨excl 3 5 (by decide) (by decide) (by decide),
    excl 5 19 (by decide) (by decide) (by decide),
    excl 7 223 (by decide) (by decide) (by decide),
    excl 19 607 (by decide) (by decide) (by decide),?_⟩
  obtain ⟨hm,_,he⟩ := mem_simple hp
  have hn : p ≠ 3967 := fun h => h3967 (h ▸ he)
  have := h31 p hm hn
  simpa [he, Nat.add_comm] using this

set_option maxRecDepth 12000 in
/-- The positive unitary identity gives an exact rational product. -/
theorem ratio {n : ℕ} (perf : ByUnitaryProduct n) :
    ∏ p ∈ n.primeFactors, (1 + 1 / (p : ℚ) ^ n.factorization p) = 2 := by
  have h1 : ∏ p ∈ n.primeFactors, (1 + (p : ℚ)^n.factorization p) = 2*(n:ℚ) := by
    exact_mod_cast perf.1
  have h2 : ∏ p ∈ n.primeFactors, (p : ℚ)^n.factorization p = n := by
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization perf.2.ne').symm
  calc
    _ = ∏ p ∈ n.primeFactors, ((1+(p:ℚ)^n.factorization p)/(p:ℚ)^n.factorization p) := by
      apply Finset.prod_congr rfl
      intro p hp
      have h0 : (p:ℚ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
      field_simp
      ring
    _ = 2 := by
      rw [Finset.prod_div_distrib,h1,h2]
      have hn : (n:ℚ) ≠ 0 := by exact_mod_cast perf.2.ne'
      field_simp

set_option maxRecDepth 12000 in
/-- Seven prescribed simple odd divisors force every additional simple prime above 2222. -/
theorem simple_lower {n q : ℕ} (perf : ByUnitaryProduct n)
    (hs : seven ⊆ simple n) (hq : q ∈ simple n) (hout : q ∉ seven) : 2223 ≤ q := by
  let T := insert q seven
  have hTs : T ⊆ simple n := Finset.insert_subset hq hs
  have hT : T ⊆ n.primeFactors := fun _ hp => (mem_simple (hTs hp)).1
  let f (p : ℕ) : ℚ := 1 + 1 / (p:ℚ)^n.factorization p
  have hlo (p : ℕ) : 1 ≤ f p := by
    dsimp [f]
    apply le_add_of_nonneg_right
    positivity
  have hp : (∏ p ∈ T, f p) ≤ 2 :=
    (Finset.prod_le_prod_of_subset_of_one_le hT
      (fun p _ => zero_le_one.trans (hlo p)) (fun p _ _ => hlo p)).trans_eq (ratio perf)
  have hh : (∏ p ∈ T, f p) = ∏ p ∈ T, (1 + 1/(p:ℚ)) := by
    apply Finset.prod_congr rfl
    intro p hp'
    simp [f,(mem_simple (hTs hp')).2.2]
  rw [hh,show T = insert q seven from rfl,Finset.prod_insert hout] at hp
  norm_num [seven, Finset.prod_insert] at hp
  have qpos : 0 < (q:ℚ) := by
    exact_mod_cast (Nat.prime_of_mem_primeFactors (mem_simple hq).1).pos
  field_simp [qpos.ne'] at hp
  by_contra! hl
  have hsmall : (q:ℚ) ≤ 2222 := by exact_mod_cast (show q ≤ 2222 by omega)
  linarith

set_option maxRecDepth 12000 in
private theorem shifted_dvd {n p : ℕ} (perf : ByUnitaryProduct n)
    (hp : p ∈ simple n) : p+1 ∣ 2*n := by
  have h := Finset.dvd_prod_of_mem (fun x => 1 + x^n.factorization x) (mem_simple hp).1
  simpa [perf.1, (mem_simple hp).2.2, Nat.add_comm] using h

set_option maxRecDepth 12000 in
/-- Every odd prime of p+1 that is outside the repeated support is simple. -/
theorem factor_closed {n c p : ℕ} {S : Finset ℕ} (perf : ByUnitaryProduct n)
    (hS : ∀ v, v ∈ S ↔ v.Prime ∧ v ≠ 2 ∧ v^2 ∣ n) (hc : c.Prime) (hc2 : c ≠ 2)
    (hout : c ∉ S) (hp : p ∈ simple n) (hd : c ∣ p+1) : c ∈ simple n := by
  have hd' := hd.trans (shifted_dvd perf hp)
  have hco := hc.coprime_iff_not_dvd.mpr
    (fun h => hc2 ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp h))
  exact simple_of_dvd perf.2.ne' hS hc hc2 (hco.dvd_of_dvd_mul_left hd') hout

set_option maxRecDepth 12000 in
/-- No square of an odd simple prime occurs in a simple shifted prime p+1. -/
theorem shifted_square_free {n c p : ℕ} (perf : ByUnitaryProduct n)
    (hc : c ∈ simple n) (hp : p ∈ simple n) : ¬ c^2 ∣ p+1 := by
  intro hd
  obtain ⟨hc',hc2,hce⟩ := mem_simple hc
  have prime := Nat.prime_of_mem_primeFactors hc'
  have co := (prime.coprime_iff_not_dvd.mpr
    (fun h => hc2 ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp h))).pow_left 2
  have hh := (prime.pow_dvd_iff_le_factorization perf.2.ne').mp
    (co.dvd_of_dvd_mul_left (hd.trans (shifted_dvd perf hp)))
  omega

end Support
end Erdos1052H2Supply

end

/-! ## Component `Erdos1052_H2_Certificate` -/

section

/-!
Finite arithmetic for the 19867-present case. Bounds are rounded upwards in
billionths. The composite filter is one-sided: any surviving composite is
retained as a possible prime. `certified_budget` is checked by kernel reduction.
-/

namespace Erdos1052Certificate

def scale : ℕ := 10^9

def divisors : List ℕ := [5,7,11,13,17,47,89,181,211,233]

def multipliers : List ℕ := [2,8,32,128,512,2048,446,1784,1214]

def possible (p : ℕ) : Bool := divisors.all fun b => p % b != 0

theorem possible_of_large_prime {p : ℕ} (hp : p.Prime) (h : 2223 ≤ p) :
    possible p = true := by
  apply List.all_eq_true.mpr
  intro b hb
  have hbnd : 1 < b ∧ b < 2223 := by
    change b ∈ [5,7,11,13,17,47,89,181,211,233] at hb
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb
    omega
  simp only [bne_iff_ne]
  intro hm
  rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hm) with h1 | h2 <;> omega

def up (n d : ℕ) : ℕ := (n+d-1)/d

def baseTail (q : ℕ) : ℕ := up (2*scale) (q-1)

def farTail (q : ℕ) : ℕ := up (2*scale) (4446*q-2)

def admissibleMultiplier (r k : ℕ) : Bool := decide (2223 ≤ k*r-1) &&
  !(r == 223 && k % 223 == 0) && !(r == 607 && k % 607 == 0) && possible (k*r-1)

def cap : ℕ → ℕ → ℕ
  | 0,q => baseTail q
  | d+1,q =>
    if 3000000 < q then baseTail q else
    up scale q + (multipliers.map (fun k => if admissibleMultiplier q k then cap d (k*q-1) else 0)).foldr max (farTail q)

def rootTerm (u k : ℕ) : ℕ :=
  let q := 2^k*u-1
  if 2223 ≤ q ∧ possible q = true then cap 3 q else 0

def ordinaryBill : ℕ :=
  cap 3 223 - up scale 223 + (cap 3 607 - up scale 607) +
  ([1,3967,19867].map fun u =>
    (((List.range 12).map fun j => rootTerm u (2*j+1)).sum + up (3*scale) (2^23*u))).sum

def seedBill : ℕ := up (2*scale) (3*(66382-1))

def smallRepeatedBill : ℕ := ([3967,19867,66382].map fun v => up scale (v*v)).sum +
  up scale (2^64)

def smoothBound : ℚ := (2001/1000 : ℚ) *
  ((3967/3966 : ℚ)*(19867/19866)*(66382/66381) - 1 - 1/3967 - 1/19867 - 1/66382)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1200000 in
theorem ordinary_bill_exact : ordinaryBill = 430293 := by decide +kernel

theorem certified_budget :
    (ordinaryBill + seedBill + smallRepeatedBill + 168 : ℕ) = 440574 ∧
    smoothBound ≤ (168:ℚ)/scale ∧
    (440574:ℚ)/scale < 1887/4196191 := by
  rw [ordinary_bill_exact]
  norm_num [smallRepeatedBill, seedBill, smoothBound, scale, up]

end Erdos1052Certificate

end

/-! ## Component `Erdos1052_H2_Multipliers` -/

section

namespace Erdos1052Certificate

private theorem oddpart_small {u : ℕ} (hu : 0 < u) (hl : u < 2223)
    (hf : ∀ b, b.Prime → b ∣ u → b = 223 ∨ b = 607) :
    u = 1 ∨ u = 223 ∨ u = 607 := by
  by_cases h1 : u = 1
  · exact Or.inl h1
  obtain ⟨b,hb,hbu⟩ := Nat.exists_prime_and_dvd h1
  obtain ⟨v,hv⟩ := hbu
  have hbb := hf b hb ⟨v,hv⟩
  by_cases hv1 : v = 1
  · rcases hbb with hb1|hb2 <;> simp_all
  obtain ⟨c,hc,hcv⟩ := Nat.exists_prime_and_dvd hv1
  have hvu : v ∣ u := hv ▸ dvd_mul_left v b
  have hcc := hf c hc (hcv.trans hvu)
  have hle := Nat.le_of_dvd (by by_contra! h; simp_all) hcv
  rcases hbb with h1|h2 <;> rcases hcc with h3|h4 <;> subst_vars <;> omega

/-- Only nine multipliers below 4446 survive the simple-prime restrictions. -/
theorem multiplier_list {k : ℕ} (hk : 0 < k) (he : Even k) (hm : k % 3 = 2)
    (hfac : ∀ b, b.Prime → b ≠ 2 → b ∣ k → b < 2223 → b = 223 ∨ b = 607) :
    4446 ≤ k ∨ k ∈ multipliers := by
  by_cases hlarge : 4446 ≤ k
  · exact Or.inl hlarge
  right
  obtain ⟨j,u,hu,heq⟩ := Nat.exists_eq_two_pow_mul_odd hk.ne'
  have hup : 0 < u := Nat.pos_of_ne_zero (by intro h; simp_all)
  have hj : 0 < j := by
    by_contra! h
    have hj0 : j = 0 := by omega
    simp [hj0] at heq
    exact (Nat.not_even_iff_odd.mpr hu) (heq ▸ he)
  have h2 : 2 ≤ 2^j := by exact (Nat.pow_le_pow_right (by decide : 0 < 2) hj)
  have hsmall : u < 2223 := by
    nlinarith [Nat.mul_le_mul_right u h2]
  have hud : u ∣ k := heq ▸ dvd_mul_left u (2^j)
  have excl2 : ¬ 2 ∣ u := fun h => (Nat.not_even_iff_odd.mpr hu) (even_iff_two_dvd.mpr h)
  have hcases := oddpart_small hup hsmall (fun b hb hbu =>
    hfac b hb (fun h => excl2 (h ▸ hbu)) (hbu.trans hud) (lt_of_le_of_lt (Nat.le_of_dvd hup hbu) hsmall))
  have hjle : j ≤ 12 := by
    by_contra! h
    have hw := Nat.pow_le_pow_right (by decide : 0 < 2) (show 13 ≤ j by omega)
    have hw' := Nat.mul_le_mul_left (2^j) (show 1 ≤ u by omega)
    norm_num at hw
    omega
  rcases hcases with h | h | h <;> subst u <;> interval_cases j <;>
    norm_num [multipliers] at heq ⊢ <;> omega

end Erdos1052Certificate

end

/-! ## Component `Erdos1052_H2_Edges` -/

section

/-! Structural connection from H2 to the local multiplier table. -/
namespace Erdos1052H2Supply.Support
open Erdos1052Certificate

theorem simple_mod_three {n q : ℕ} (perf : ByUnitaryProduct n) (hs : seven ⊆ simple n)
    (hq : q ∈ simple n) (h3 : q ≠ 3) (h5 : q ≠ 5) : q % 3 = 1 := by
  have qp := Nat.prime_of_mem_primeFactors (mem_simple hq).1
  have hn : ¬ 3 ∣ q := fun hd => h3 ((Nat.prime_dvd_prime_iff_eq (by decide) qp).mp hd).symm
  have hn' : ¬ 3 ∣ q+1 := fun hd => h5 (source_unique perf (hs (by decide : 3 ∈ seven))
    hq (hs (by decide : 5 ∈ seven)) hd (by decide))
  omega

/-- Every edge from an additional simple prime is either large or represented
in the finite multiplier table, and always passes its one-sided primality tests. -/
theorem edge_admitted {n r p : ℕ} {S : Finset ℕ}
    (perf : ByUnitaryProduct n) (hs : seven ⊆ simple n)
    (hS : ∀ v, v ∈ S ↔ v.Prime ∧ v ≠ 2 ∧ v^2 ∣ n)
    (hgap : ∀ v ∈ S, v ≠ 3967 → 7756 ≤ v)
    (h3967 : n.factorization 3967 ≠ 1)
    (h31 : ∀ q ∈ n.primeFactors, q ≠ 3967 → ¬ 31 ∣ 1 + q ^ n.factorization q)
    (hr : r ∈ simple n) (hp : p ∈ simple n) (ho : p ∉ seven)
    (hd : r ∣ p+1) :
    ∃ k, p+1 = k*r ∧ 2 ≤ k ∧ k%3=2 ∧ (4446 ≤ k ∨ k ∈ multipliers) ∧
      admissibleMultiplier r k = true := by
  obtain ⟨k,hk⟩ := hd
  rw [mul_comm] at hk
  have hsat := saturated perf hs h3967 h31 hp ho
  have hpr := Nat.prime_of_mem_primeFactors (mem_simple hr).1
  have hpp := Nat.prime_of_mem_primeFactors (mem_simple hp).1
  have lower := simple_lower perf hs hp ho
  have rq3 : r ≠ 3 := fun h => hsat.1 (h ▸ ⟨k, hk.trans (mul_comm k r)⟩)
  have rq5 : r ≠ 5 := fun h => hsat.2.1 (h ▸ ⟨k, hk.trans (mul_comm k r)⟩)
  have r3 := simple_mod_three perf hs hr rq3 rq5
  have p3 := simple_mod_three perf hs hp (by omega) (by omega)
  have rm := Nat.odd_iff.mp (hpr.odd_of_ne_two (mem_simple hr).2.1)
  have pm := Nat.odd_iff.mp (hpp.odd_of_ne_two (mem_simple hp).2.1)
  have k2 := congrArg (fun x => x%2) hk
  change (p+1)%2=(k*r)%2 at k2
  rw [Nat.mul_mod, rm, mul_one, Nat.mod_mod] at k2
  have k3 := congrArg (fun x => x%3) hk
  change (p+1)%3=(k*r)%3 at k3
  rw [Nat.mul_mod, r3, mul_one, Nat.mod_mod] at k3
  have hm : k%3=2 := by omega
  have ke : Even k := Nat.even_iff.mpr (by omega)
  have hpos : 0 < k := by
    by_contra! h
    have hh : k=0 := by omega
    simp [hh] at hk
  have hfac (b : ℕ) (hb : b.Prime) (hb2 : b ≠ 2) (hbk : b ∣ k) (hlo : b < 2223) :
      b=223 ∨ b=607 := by
    have hbshift : b ∣ p+1 := hk ▸ (hbk.trans (dvd_mul_right k r))
    have hnot : b ∉ S := fun h => (hgap b h (by omega)).not_gt (by omega)
    have hbs := factor_closed perf hS hb hb2 hnot hp hbshift
    have hb7 : b ∈ seven := by
      by_contra hh
      have := simple_lower perf hs hbs hh
      omega
    simp only [seven,Finset.mem_insert,Finset.mem_singleton] at hb7
    rcases hb7 with he|he|he|he|he|he|he
    · exact (hsat.1 (he ▸ hbshift)).elim
    · exact (hsat.2.1 (he ▸ hbshift)).elim
    · exact (hsat.2.2.1 (he ▸ hbshift)).elim
    · exact (hsat.2.2.2.1 (he ▸ hbshift)).elim
    · exact (hsat.2.2.2.2 (he ▸ hbshift)).elim
    · exact Or.inl he
    · exact Or.inr he
  have hlist := multiplier_list hpos ke hm hfac
  have nself : ¬ r ∣ k := fun h => (shifted_square_free perf hr hp)
    (hk ▸ (by simpa [pow_two] using (Nat.mul_dvd_mul h (dvd_refl r))))
  have rel : k*r - 1 = p := by omega
  have exclude223 : ¬(r=223 ∧ k%223=0) := by
    rintro ⟨rfl,h⟩
    exact nself (Nat.dvd_of_mod_eq_zero h)
  have exclude607 : ¬(r=607 ∧ k%607=0) := by
    rintro ⟨rfl,h⟩
    exact nself (Nat.dvd_of_mod_eq_zero h)
  refine ⟨k,hk,by omega,hm,hlist,?_⟩
  simp [admissibleMultiplier,rel,lower,possible_of_large_prime hpp lower]
  exact ⟨not_and_or.mp exclude223, not_and_or.mp exclude607⟩

/-- Number-theoretic inputs to the reciprocal budget, all extracted from H2. -/
structure ForestInputs (n : ℕ) (S : Finset ℕ) : Prop where
  binary : 64 ≤ padicValNat 2 n
  support : ∃ z, S = {z,19867,3967} ∧ z % 3 = 2 ∧ 66382 ≤ z
  seven_mem : seven ⊆ simple n
  ratio : ∏ p ∈ n.primeFactors, (1 + 1 / (p : ℚ) ^ n.factorization p) = 2
  large : ∀ {p}, p ∈ simple n → p ∉ seven → 2223 ≤ p
  residue : ∀ {p}, p ∈ simple n → p ∉ seven → p%3=1
  unique : ∀ {c p q}, c ∈ simple n → p ∈ simple n → q ∈ simple n →
    c ∣ p+1 → c ∣ q+1 → p=q
  closed : ∀ {c p}, c.Prime → c≠2 → c ∉ S → p ∈ simple n → c ∣ p+1 → c ∈ simple n
  avoids : ∀ {p}, p ∈ simple n → p ∉ seven →
    ¬ 3 ∣ p+1 ∧ ¬ 5 ∣ p+1 ∧ ¬ 7 ∣ p+1 ∧ ¬ 19 ∣ p+1 ∧ ¬ 31 ∣ p+1
  shift : ∀ {r p}, r ∈ simple n → p ∈ simple n → p ∉ seven → r ∣ p+1 →
    ∃ k, p+1=k*r ∧ 2≤k ∧ k%3=2 ∧ (4446≤k ∨ k ∈ multipliers) ∧ admissibleMultiplier r k = true

set_option maxHeartbeats 1000000 in
theorem inputs_of_h2 {n : ℕ} {S : Finset ℕ}
    (perf : ByUnitaryProduct n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hadm : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hcap : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n)
    (h31 : 31 ∣ n) (h223 : 223 ∣ n) (h607 : 607 ∣ n)
    (hN : ∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z))
    (h16 : 16 ∣ padicValNat 2 n) (h64 : padicValNat 2 n % 64 ≠ 32)
    (hsmall : ∀ q : ℕ, q.Prime → q ∣ n → q < 152 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31)
    (h991 : ¬ 991 ∣ n) (hx : 3967 ∈ S)
    (hgap : ∀ z ∈ S, z ≠ 3967 → 7756 ≤ z ∧
      (3 ≤ S.card → 15292 ≤ z) ∧ (4 ≤ S.card → 50003 ≤ z))
    (h31source : ∀ q ∈ n.primeFactors, q ≠ 3967 → ¬ 31 ∣ 1 + q ^ n.factorization q)
    (hu : 19867 ∣ n) : ForestInputs n S := by
  obtain ⟨ha,hf,h32⟩ := restrictions_of_19867_dividing perf hS hadm hcap h3 h5 h19 hN
    h16 h64 hsmall h991 hx hgap hu
  have gap := fun q hq hne => (hgap q hq hne).1
  have gap4 := fun q hq hne => (hgap q hq hne).2.2
  have hs := seven_mem perf.2.ne' hS gap h3 h5 h7 h19 h31 h223 h607
  have dd : 4 ∣ 2*n := by
    have hh := Finset.dvd_prod_of_mem (fun t => 1 + t^n.factorization t)
      (mem_simple (hs (by decide : 3 ∈ seven))).1
    rw [perf.1, (mem_simple (hs (by decide : 3 ∈ seven))).2.2, pow_one] at hh
    exact hh
  have two : 2 ∣ n := by
    clear * - dd
    omega
  have apos := Nat.prime_two.factorization_pos_of_dvd perf.2.ne' two
  rw [Nat.factorization_def n Nat.prime_two] at apos
  have pS : 19867 ∈ S := (hS _).mpr ⟨by norm_num,by decide,
    ((by norm_num : Nat.Prime 19867).pow_dvd_iff_le_factorization perf.2.ne').mpr
      ((by decide : 2 ≤ 32).trans (Nat.le_of_dvd hf h32))⟩
  obtain ⟨z,hz,_,hm⟩ := (hN S subset_rfl (fun q hq => ⟨((hS q).mp hq).1,hadm q hq⟩) hcap).1
  have seed := seed_lower_weight hx pS hz hm (hadm _ hz).1 gap4 hcap
  have hr := ((hS _).mp hx).1.pow_dvd_iff_le_factorization perf.2.ne' |>.mp ((hS _).mp hx).2.2
  have hrne : n.factorization 3967 ≠ 1 := by
    clear * - hr
    omega
  refine ⟨Nat.le_of_dvd apos ha, ⟨z,repeated_support_eq hx pS hz hm gap4,hm,seed⟩,
    hs,ratio perf,fun hp ho => simple_lower perf hs hp ho,?_,
    fun hc hp hq => source_unique perf hc hp hq,
    fun hc h2 hn hp hd => factor_closed perf hS hc h2 hn hp hd,
    fun hp ho => saturated perf hs hrne h31source hp ho,
    fun hr' hp ho hd => edge_admitted perf hs hS gap hrne h31source hr' hp ho hd⟩
  intro p hp ho
  have b := simple_lower perf hs hp ho
  exact simple_mod_three perf hs hp (by clear * - b; omega) (by clear * - b; omega)

end Erdos1052H2Supply.Support

end

/-! ## Component `Erdos1052_H2_DivisorPaths` -/

section

/-!
# Finite sums along injectively assigned divisor paths

For a nonroot `p`, `g p` is the smaller prime selected from its successor
`p + 1`. The balance theorem uses only injectivity and the local inequality,
so it also applies after collapsing or truncating paths.
-/

namespace Erdos1052PathBudget

/-- Each nonroot's charge and remaining allowance can be paid from its
image's allowance. Injectivity prevents spending an allowance twice. -/
theorem finite_path_budget {α : Type*} [DecidableEq α] (S R : Finset α)
    (g : α → α) (charge allowance : α → ℚ) (hR : R ⊆ S)
    (hmem : ∀ p ∈ S \ R, g p ∈ S)
    (hinj : Set.InjOn g ↑(S \ R))
    (hpos : ∀ p ∈ S, 0 ≤ allowance p)
    (hedge : ∀ p ∈ S \ R, charge p + allowance p ≤ allowance (g p)) :
    ∑ p ∈ S, charge p ≤ ∑ r ∈ R, (charge r + allowance r) := by
  have hs :
      ∑ p ∈ S \ R, (charge p + allowance p) ≤ ∑ q ∈ S, allowance q := calc
    _ ≤ ∑ p ∈ S \ R, allowance (g p) := Finset.sum_le_sum hedge
    _ = ∑ q ∈ (S \ R).image g, allowance q := (Finset.sum_image hinj).symm
    _ ≤ ∑ q ∈ S, allowance q :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmem)
        (fun q hq _ => hpos q hq)
  rw [Finset.sum_add_distrib, Finset.sum_sdiff_eq_sub hR,
    Finset.sum_sdiff_eq_sub hR] at hs
  rw [Finset.sum_add_distrib]
  linarith

/-- A reciprocal-sum certificate stated in terms of caps that include the
charge at the current prime. This is the form used for a rational path table. -/
theorem reciprocal_path_budget (S R : Finset ℕ) (g : ℕ → ℕ)
    (cap : ℕ → ℚ) (hR : R ⊆ S)
    (hmem : ∀ p ∈ S \ R, g p ∈ S) (hinj : Set.InjOn g ↑(S \ R))
    (hcover : ∀ p ∈ S, 1 / (p : ℚ) ≤ cap p)
    (hedge : ∀ p ∈ S \ R, 1 / ((g p : ℕ) : ℚ) + cap p ≤ cap (g p)) :
    ∑ p ∈ S, 1 / (p : ℚ) ≤ ∑ r ∈ R, cap r := by
  have h := finite_path_budget S R g (fun p => 1 / (p : ℚ))
    (fun p => cap p - 1 / (p : ℚ)) hR hmem hinj
    (fun p hp => sub_nonneg.mpr (hcover p hp))
    (fun p hp => by linarith [hedge p hp])
  simpa using h

/-- For a path with `2*q - 1 ≤ p`, a universal rational cap is
`2/(p-1)`. Even at `p = 2*q - 1` the successor step pays for `1/q`. -/
theorem doubled_path_cap {p q : ℕ} (hq : 1 < q) (hpq : 2*q ≤ p+1) :
    (1:ℚ)/(q:ℚ) + 2/((p:ℚ)-1) ≤ 2/((q:ℚ)-1) := by
  have hq' : (1:ℚ) < q := by exact_mod_cast hq
  have hpq' : 2*(q:ℚ) ≤ p+1 := by exact_mod_cast hpq
  have hq0 : 0 < (q:ℚ) := by linarith
  have hq1 : 0 < (q:ℚ)-1 := by linarith
  have hp1 : 0 < (p:ℚ)-1 := by linarith
  have h1 : (1:ℚ)/(q:ℚ) ≤ 1/((q:ℚ)-1) :=
    (div_le_div_iff₀ hq0 hq1).mpr (by linarith)
  have h2 : (2:ℚ)/((p:ℚ)-1) ≤ 1/((q:ℚ)-1) := by
    apply (div_le_div_iff₀ hp1 hq1).mpr
    linarith
  calc
    _ ≤ 1/((q:ℚ)-1) + 1/((q:ℚ)-1) := add_le_add h1 h2
    _ = _ := by rw [← add_div]; norm_num


/-- Multiplicative path accounting for positive factors. The allowance
is an upper bound on the product of factors strictly above its vertex. -/
theorem finite_path_product {α : Type*} [DecidableEq α] (S R : Finset α)
    (g : α → α) (factor allowance : α → ℚ) (hR : R ⊆ S)
    (hmem : ∀ p ∈ S \ R, g p ∈ S) (hinj : Set.InjOn g ↑(S \ R))
    (hf : ∀ p ∈ S, 0 ≤ factor p) (hpos : ∀ p ∈ S, 1 ≤ allowance p)
    (hedge : ∀ p ∈ S \ R, factor p * allowance p ≤ allowance (g p)) :
    ∏ p ∈ S, factor p ≤ ∏ r ∈ R, (factor r * allowance r) := by
  have him := Finset.image_subset_iff.mpr hmem
  have hs : ∏ p ∈ S \ R, (factor p * allowance p) ≤ ∏ q ∈ S, allowance q := calc
    _ ≤ ∏ p ∈ S \ R, allowance (g p) :=
      Finset.prod_le_prod (fun p hp => mul_nonneg (hf _ (Finset.sdiff_subset hp))
        (zero_le_one.trans (hpos _ (Finset.sdiff_subset hp)))) hedge
    _ = ∏ q ∈ (S \ R).image g, allowance q := (Finset.prod_image hinj).symm
    _ ≤ ∏ q ∈ S, allowance q := Finset.prod_le_prod_of_subset_of_one_le him
      (fun q h => zero_le_one.trans (hpos q (him h))) (fun q h _ => hpos q h)
  rw [Finset.prod_mul_distrib, ← Finset.prod_sdiff hR (f:=allowance), mul_comm
    (∏ x ∈ S \ R, allowance x)] at hs
  have hd := le_of_mul_le_mul_right hs (Finset.prod_pos (fun i hi =>
    zero_lt_one.trans_le (hpos i (Finset.sdiff_subset hi))))
  rw [← Finset.prod_sdiff hR (f:=factor), Finset.prod_mul_distrib, mul_comm (∏ i ∈ R, factor i)]
  exact mul_le_mul_of_nonneg_right hd (Finset.prod_nonneg (fun i hi => hf i (hR hi)))

/-- Two different simple prime factors cannot supply the same odd prime
of valuation one. This derives the injectivity required by path accounting
directly from the integer unitary-divisor product identity. -/
theorem simple_supplier_unique {n p u q : ℕ} (hn : n ≠ 0)
    (hprod : ∏ z ∈ n.primeFactors, (1 + z ^ n.factorization z) = 2 * n)
    (hp : p ∈ n.primeFactors) (hu : u ∈ n.primeFactors)
    (hep : n.factorization p = 1) (heu : n.factorization u = 1)
    (hq : q.Prime) (hodd : q ≠ 2) (heq : n.factorization q = 1)
    (hqp : q ∣ p+1) (hqu : q ∣ u+1) : p = u := by
  by_contra hne
  have hsub : ({p,u} : Finset ℕ) ⊆ n.primeFactors := by
    simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using And.intro hp hu
  have hd := Finset.prod_dvd_prod_of_subset _ _ (fun x => 1+x^n.factorization x) hsub
  rw [hprod, Finset.prod_insert (by simpa using hne), Finset.prod_singleton, hep, heu,
    pow_one, pow_one] at hd
  have hs : q^2 ∣ 2*n := by
    simpa only [pow_two, Nat.add_comm 1] using
      (Nat.mul_dvd_mul hqp hqu).trans (by simpa only [Nat.add_comm 1] using hd)
  have hcop : q.Coprime 2 := hq.coprime_iff_not_dvd.mpr (fun h =>
    hodd (le_antisymm (Nat.le_of_dvd (by decide : 0 < 2) h) hq.two_le))
  have hf := (hq.pow_dvd_iff_le_factorization hn).mp
    ((hcop.pow_left 2).dvd_of_dvd_mul_left hs)
  omega

/-- Select a simple odd divisor of each nonroot successor. The selected
divisors are automatically distinct, and each successor prime `p` obeys
`2 * g p ≤ p+1`. The hypothesis `hselect` permits any deterministic
choice of simple divisor, including the least one used in a sieve. -/
theorem simple_path_selection {n : ℕ} (hn : n ≠ 0)
    (hprod : ∏ z ∈ n.primeFactors, (1 + z ^ n.factorization z) = 2 * n)
    (U R : Finset ℕ) (hsub : U ⊆ n.primeFactors)
    (hodd : ∀ p ∈ U, p ≠ 2) (hsimple : ∀ p ∈ U, n.factorization p = 1)
    (g : ℕ → ℕ) (hmem : ∀ p ∈ U \ R, g p ∈ U)
    (hselect : ∀ p ∈ U \ R, g p ∣ p+1) :
    Set.InjOn g ↑(U \ R) ∧ ∀ p ∈ U \ R, 2 * g p ≤ p+1 := by
  refine ⟨?_,?_⟩
  · intro p hp u hu heq
    have hqp := hmem p hp
    have hpU := Finset.sdiff_subset hp
    have huU := Finset.sdiff_subset hu
    exact simple_supplier_unique hn hprod (hsub hpU) (hsub huU) (hsimple p hpU)
      (hsimple u huU) (Nat.prime_of_mem_primeFactors (hsub hqp)) (hodd _ hqp)
      (hsimple _ hqp) (hselect p hp) (heq ▸ hselect u hu)
  · intro p hp
    have hpU := Finset.sdiff_subset hp
    have hqp := hmem p hp
    have hp' := Nat.odd_iff.mp ((Nat.prime_of_mem_primeFactors (hsub hpU)).odd_of_ne_two (hodd p hpU))
    have hq' := Nat.odd_iff.mp ((Nat.prime_of_mem_primeFactors (hsub hqp)).odd_of_ne_two (hodd _ hqp))
    have hcop := Nat.prime_two.coprime_iff_not_dvd.mpr (show ¬ 2 ∣ g p by omega)
    exact Nat.le_of_dvd (by omega) (hcop.mul_dvd_of_dvd_of_dvd (by omega) (hselect p hp))

/-- A finite reciprocal-mass bound, valid even if the sum exceeds one. -/
theorem product_times_one_sub_sum_le_one {α : Type*} (S : Finset α)
    (x : α → ℚ) (hx : ∀ p ∈ S, 0 ≤ x p) :
    (∏ p ∈ S, (1+x p)) * (1-∑ p ∈ S, x p) ≤ 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    have ha := hx a (Finset.mem_insert_self _ _)
    have hx' := fun p (hp : p ∈ s) => hx p (Finset.mem_insert_of_mem hp)
    have hsum := Finset.sum_nonneg hx'
    have hprod : 0 ≤ ∏ p ∈ s, (1+x p) :=
      Finset.prod_nonneg (fun p hp => by linarith [hx' p hp])
    rw [Finset.prod_insert has,Finset.sum_insert has]
    calc
      _ = (∏ p ∈ s, (1+x p)) * ((1+x a)*(1-(x a + ∑ p ∈ s, x p))) := by ring
      _ ≤ (∏ p ∈ s, (1+x p)) * (1-∑ p ∈ s, x p) := by
        apply mul_le_mul_of_nonneg_left _ hprod
        nlinarith [mul_nonneg ha hsum, sq_nonneg (x a)]
      _ ≤ 1 := ih hx'

/-- If `C` is the product of mandatory factors and the total ratio is two,
the reciprocal mass of all other factors must be at least `1-C/2`. -/
theorem residual_mass_lower {α : Type*} (S : Finset α) (x : α → ℚ) {C : ℚ}
    (hx : ∀ p ∈ S, 0 ≤ x p) (hc : 0 ≤ C)
    (hratio : C * (∏ p ∈ S, (1+x p)) = 2) :
    1 - C/2 ≤ ∑ p ∈ S, x p := by
  have h := mul_le_mul_of_nonneg_left (product_times_one_sub_sum_le_one S x hx) hc
  rw [← mul_assoc, hratio, mul_one] at h
  linarith

/-- Instantiate the necessary residual threshold for the seven fixed factors. -/
theorem mandatory_mass_lower {α : Type*} (S : Finset α) (x : α → ℚ)
    (hx : ∀ p ∈ S, 0 ≤ x p)
    (hratio : (8388608/4196191:ℚ) * (∏ p ∈ S, (1+x p)) = 2) :
    (1887/4196191:ℚ) ≤ ∑ p ∈ S, x p := by
  have h := residual_mass_lower S x hx (by norm_num : (0:ℚ) ≤ 8388608/4196191) hratio
  norm_num at h ⊢
  exact h

end Erdos1052PathBudget

end

/-! ## Component `Erdos1052_H2_ChainCaps` -/

section

namespace Erdos1052Certificate

/-- All possibilities allowed in the finite arithmetic calculation. -/
def AdmissibleEdge (q p : ℕ) : Prop :=
  2*q ≤ p+1 ∧ (4446*q ≤ p+1 ∨ ∃ k ∈ multipliers, p = k*q-1 ∧ admissibleMultiplier q k = true)

def mass (l : List ℕ) : ℚ := (l.map fun r => (1:ℚ)/r).sum

private theorem mass_cons (q : ℕ) (l : List ℕ) :
    mass (q::l) = 1/(q:ℚ) + mass l := by simp [mass]

theorem universal_cap {r : ℕ} (rest : List ℕ) (hr : 1 < r)
    (he : (r::rest).IsChain AdmissibleEdge) : mass (r::rest) ≤ 2/((r:ℚ)-1) := by
  induction rest generalizing r with
  | nil =>
    have hr' : (1:ℚ) < r := by exact_mod_cast hr
    rw [mass_cons]
    change 1/(r:ℚ) + 0 ≤ _
    rw [add_zero]
    apply (div_le_div_iff₀ (show 0 < (r:ℚ) by linarith) (show 0 < (r:ℚ)-1 by linarith)).mpr
    linarith
  | cons p tail ih =>
    obtain ⟨hp,hrest⟩ := List.isChain_cons_cons.mp he
    have hmin := hp.1
    rw [mass_cons]
    exact (add_le_add (le_refl (1/(r:ℚ))) (ih (by omega) hrest)).trans
      (Erdos1052PathBudget.doubled_path_cap hr hmin)

private theorem up_bound (n d : ℕ) (hd : 0 < d) : (n:ℚ)/d ≤ (up n d : ℕ) := by
  have hm := Nat.div_add_mod (n+d-1) d
  have ht := Nat.mod_lt (n+d-1) hd
  have hn : n ≤ up n d * d := by
    unfold up
    rw [Nat.mul_comm]
    omega
  apply (div_le_iff₀ (by exact_mod_cast hd)).mpr
  exact_mod_cast hn

private theorem current_bound {q : ℕ} (hq : 1 < q) :
    (scale:ℚ) * (1/(q:ℚ)) ≤ (up scale q : ℕ) := by
  simpa [div_eq_mul_inv] using up_bound scale q (by omega)

private theorem tail_bound {r : ℕ} (hr : 1 < r) :
    (scale:ℚ) * (2/((r:ℚ)-1)) ≤ (baseTail r : ℕ) := by
  have h := up_bound (2*scale) (r-1) (by omega)
  rw [Nat.cast_sub (by omega : 1 ≤ r),Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat] at h
  simpa [baseTail, mul_div_assoc', mul_comm] using h

private theorem far_bound {r p : ℕ} (hr : 1 < r) (hp : 4446*r ≤ p+1) :
    (scale:ℚ) * (2/((p:ℚ)-1)) ≤ (farTail r : ℕ) := by
  have h := up_bound (2*scale) (4446*r-2) (by omega)
  have hd : 4446*r-2 ≤ p-1 := by omega
  have hm : ((4446*r-2 : ℕ):ℚ) ≤ ((p-1 : ℕ):ℚ) := by exact_mod_cast hd
  have hz : 0 < ((4446*r-2 : ℕ):ℚ) := by exact_mod_cast (show 0 < 4446*r-2 by omega)
  have aux := div_le_div_of_nonneg_left (by positivity : (0:ℚ) ≤ ((2*scale:ℕ):ℚ)) hz hm
  have hh := aux.trans h
  rw [Nat.cast_sub (by omega : 1 ≤ p),Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat] at hh
  simpa [farTail, mul_div_assoc',mul_comm] using hh

private theorem le_fold_max (l : List ℕ) (b : ℕ) : b ≤ l.foldr max b := by
  induction l with
  | nil => simp
  | cons a l ih => exact le_trans ih (le_max_right _ _)

private theorem mem_le_fold_max (l : List ℕ) (b v : ℕ) (hv : v ∈ l) :
    v ≤ l.foldr max b := by
  induction l with
  | nil => simp at hv
  | cons a l ih =>
    rcases List.mem_cons.mp hv with h | h
    · subst a; exact le_max_left _ _
    · exact le_trans (ih h) (le_max_right _ _)

/-- The scale times the reciprocal mass of every permitted path is bounded
by its rounded numerical cap, at any chosen recursion depth. -/
theorem path_cap (d r : ℕ) (rest : List ℕ) (hr : 1 < r)
    (he : (r::rest).IsChain AdmissibleEdge) :
    (scale:ℚ) * mass (r::rest) ≤ (cap d r : ℕ) := by
  induction d generalizing r rest with
  | zero =>
    exact (mul_le_mul_of_nonneg_left (universal_cap rest hr he) (by positivity)).trans (tail_bound hr)
  | succ d ih =>
    change _ ≤ ((if _ then _ else _ : ℕ):ℚ)
    split
    · exact (mul_le_mul_of_nonneg_left (universal_cap rest hr he) (by positivity)).trans (tail_bound hr)
    · rw [Nat.cast_add, mass_cons, mul_add]
      apply add_le_add (current_bound hr)
      cases rest with
      | nil => simp [mass]
      | cons p tail =>
        obtain ⟨h,hrest⟩ := List.isChain_cons_cons.mp he
        obtain ⟨hmin,hposs⟩ := h
        have hp : 1 < p := by omega
        rcases hposs with hfar | ⟨k,hk,rfl,ha⟩
        · have hh := (mul_le_mul_of_nonneg_left (universal_cap tail hp hrest)
            (show 0 ≤ (scale:ℚ) by positivity)).trans (far_bound hr hfar)
          exact hh.trans (by exact_mod_cast le_fold_max _ _)
        · have hmem : cap d (k*r-1) ∈ multipliers.map
                (fun k => if admissibleMultiplier r k then cap d (k*r-1) else 0) := by
            exact List.mem_map.mpr ⟨k,hk,by simp [ha]⟩
          exact (ih (k*r-1) tail hp hrest).trans (by exact_mod_cast mem_le_fold_max _ _ _ hmem)

end Erdos1052Certificate

end

/-! ## Component `Erdos1052_H2_RootPaths` -/

section

/-! An injective assignment to strictly smaller children identifies the
finite set as disjoint ascending paths. A bound on each admissible path
can therefore depend on its starting root and its own sequence of edges. -/

namespace Erdos1052PathBudget

/-- Vertices strictly above `q` on a path, listed in ascending order. -/
private noncomputable def above (N : ℕ) (E : ℕ → ℕ → Prop)
    (hE : ∀ q p, E q p → q < p ∧ p ≤ N) (q : ℕ) : List ℕ := open Classical in
  if h : ∃ p, E q p then
    h.choose :: above N E hE h.choose
  else []
termination_by N+1-q
decreasing_by
  have := hE _ _ h.choose_spec
  omega

private theorem above_chain (N : ℕ) (E : ℕ → ℕ → Prop)
    (hE : ∀ q p, E q p → q < p ∧ p ≤ N) (q : ℕ) :
    (q :: above N E hE q).IsChain E := by
  classical
  rw [above]
  split
  next h => exact List.isChain_cons_cons.mpr ⟨h.choose_spec, above_chain N E hE h.choose⟩
  next => exact List.IsChain.singleton _
termination_by N+1-q
decreasing_by
  rename_i h
  have := hE _ _ h.choose_spec
  omega

private theorem above_step (N : ℕ) (E : ℕ → ℕ → Prop)
    (hE : ∀ q p, E q p → q < p ∧ p ≤ N)
    (hunique : ∀ q p u, E q p → E q u → p = u) {q p : ℕ} (he : E q p) :
    above N E hE q = p :: above N E hE p := by
  classical
  rw [above]
  split
  next h => rw [hunique q _ p h.choose_spec he]
  next h => exact (h ⟨p, he⟩).elim

/-- Sum local charges over all vertices using a separately proved list bound
for each root. The list-bound hypothesis may use any overapproximation of the
actual ascending edge relation. -/
theorem root_path_budget (S R : Finset ℕ) (g : ℕ → ℕ) (Allowed : ℕ → ℕ → Prop)
    (charge cap : ℕ → ℚ) (hR : R ⊆ S)
    (hmem : ∀ p ∈ S \ R, g p ∈ S) (hinj : Set.InjOn g ↑(S \ R))
    (hdesc : ∀ p ∈ S \ R, g p < p)
    (hallowed : ∀ p ∈ S \ R, Allowed (g p) p)
    (hpos : ∀ p, 0 ≤ charge p)
    (hcap : ∀ r ∈ R, ∀ rest : List ℕ, (r :: rest).IsChain Allowed →
      ((r :: rest).map charge).sum ≤ cap r) :
    ∑ p ∈ S, charge p ≤ ∑ r ∈ R, cap r := by
  let N := S.sup id
  let E : ℕ → ℕ → Prop := fun q p => p ∈ S \ R ∧ g p = q
  have hs (q p : ℕ) (he : E q p) : q < p ∧ p ≤ N := by
    obtain ⟨hm, rfl⟩ := he
    exact ⟨hdesc p hm, Finset.le_sup (f:=id) (Finset.sdiff_subset hm)⟩
  have hu (q p u : ℕ) (hp : E q p) (hu : E q u) : p = u :=
    hinj hp.1 hu.1 (hp.2.trans hu.2.symm)
  let allowance := fun q => ((above N E hs q).map charge).sum
  have ha (p : ℕ) : 0 ≤ allowance p := by
    apply List.sum_nonneg
    intro u hu
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hu
    exact hpos j
  have hedge (p : ℕ) (hp : p ∈ S \ R) : charge p + allowance p ≤ allowance (g p) := by
    dsimp only [allowance]
    have he : E (g p) p := ⟨hp,rfl⟩
    rw [above_step N E hs hu he]
    simp
  have budget := finite_path_budget S R g charge allowance hR hmem hinj (fun p _ => ha p) hedge
  apply budget.trans (Finset.sum_le_sum _)
  intro r hr
  have actual := above_chain N E hs r
  have allowed := List.IsChain.imp (S:=Allowed)
    (fun {q p} (he : E q p) => he.2 ▸ hallowed p he.1) actual
  simpa only [List.map_cons, List.sum_cons, allowance] using hcap r hr _ allowed

/-- Remove charges at already-accounted roots after applying a list bound.
The cap for each such root then pays only for its continuation. -/
theorem subtract_known_root_charges (S R K : Finset ℕ)
    (charge cap : ℕ → ℚ) (hKS : K ⊆ S) (hKR : K ⊆ R)
    (h : ∑ p ∈ S, charge p ≤ ∑ r ∈ R, cap r) :
    ∑ p ∈ S \ K, charge p ≤
      (∑ r ∈ R \ K, cap r) + ∑ r ∈ K, (cap r-charge r) := by
  rw [Finset.sum_sdiff_eq_sub hKS, Finset.sum_sdiff_eq_sub hKR, Finset.sum_sub_distrib]
  linarith

end Erdos1052PathBudget

end

/-! ## Component `Erdos1052_H2_Graph` -/

section

/-! The actual finite graph of simple primes, its two distinguished roots,
and the odd-part factorization of every remaining root. -/

namespace Erdos1052H2Supply.Support

open Erdos1052Certificate Erdos1052PathBudget

def five : Finset ℕ := {3,5,7,19,31}
def special : Finset ℕ := {223,607}
def vertices (n : ℕ) : Finset ℕ := simple n \ five
def roots (n : ℕ) : Finset ℕ :=
  (vertices n).filter fun p => ∀ q ∈ vertices n, ¬ q ∣ p+1

theorem vertices_without_special (n : ℕ) : vertices n \ special = simple n \ seven := by
  ext p
  simp only [vertices, Finset.mem_sdiff, five, special, seven,
    Finset.mem_insert, Finset.mem_singleton]
  tauto

theorem mem_vertex {n p : ℕ} (h : p ∈ vertices n) : p ∈ simple n :=
  (Finset.mem_sdiff.mp h).1

theorem roots_subset (n : ℕ) : roots n ⊆ vertices n := Finset.filter_subset _ _

private theorem vertex_cases {n p : ℕ} {S : Finset ℕ} (I : ForestInputs n S)
    (hp : p ∈ vertices n) : p=223 ∨ p=607 ∨ 2223≤p := by
  by_cases hh : p ∈ special
  · simp only [special, Finset.mem_insert, Finset.mem_singleton] at hh
    tauto
  · exact Or.inr (Or.inr (I.large (mem_vertex hp)
      ((Finset.mem_sdiff.mp ((vertices_without_special n) ▸ Finset.mem_sdiff.mpr ⟨hp,hh⟩)).2)))

theorem special_roots {n : ℕ} {S : Finset ℕ} (I : ForestInputs n S) : special ⊆ roots n := by
  intro p hp
  have hs : special ⊆ seven := by decide
  have hv : p ∈ vertices n := Finset.mem_sdiff.mpr ⟨I.seven_mem (hs hp), by
    simp only [special, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> decide⟩
  apply Finset.mem_filter.mpr
  refine ⟨hv,?_⟩
  intro q hq hd
  have hl := Nat.le_of_dvd (by omega : 0 < p+1) hd
  have cs := vertex_cases I hq
  simp only [special, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl
  all_goals rcases cs with rfl | rfl | hbig
  all_goals norm_num at hd
  all_goals omega

private theorem split_exists (p : ℕ) : ∃ k u : ℕ, Odd u ∧ p+1 = 2^k*u :=
  Nat.exists_eq_two_pow_mul_odd (by omega)
noncomputable def rootIndex (p : ℕ) : ℕ := (split_exists p).choose
noncomputable def rootOddPart (p : ℕ) : ℕ := (split_exists p).choose_spec.choose

theorem root_split (p : ℕ) :
    Odd (rootOddPart p) ∧ p+1 = 2^(rootIndex p)*(rootOddPart p) :=
  (split_exists p).choose_spec.choose_spec

theorem root_data {n p : ℕ} {S : Finset ℕ} (I : ForestInputs n S)
    (hp : p ∈ roots n \ special) :
    p.Prime ∧ 2223 ≤ p ∧ p%3=1 ∧ 1 ≤ rootIndex p ∧ Odd (rootOddPart p) ∧
      p+1 = 2^(rootIndex p)*rootOddPart p ∧
      ∀ q, q.Prime → q ∣ rootOddPart p → q ∈ S := by
  obtain ⟨hr, hx⟩ := Finset.mem_sdiff.mp hp
  obtain ⟨hv,hroot⟩ := Finset.mem_filter.mp hr
  have ho : p ∉ seven := (Finset.mem_sdiff.mp
    (show p ∈ simple n \ seven from vertices_without_special n ▸ Finset.mem_sdiff.mpr ⟨hv,hx⟩)).2
  have hs := mem_vertex hv
  obtain ⟨hm, he, _⟩ := mem_simple hs
  have hprime := Nat.prime_of_mem_primeFactors hm
  have hodd := Nat.odd_iff.mp (hprime.odd_of_ne_two he)
  obtain ⟨hu,hku⟩ := root_split p
  have hu' := Nat.odd_iff.mp hu
  have hk : 1 ≤ rootIndex p := by
    by_contra! h
    have hzero : rootIndex p = 0 := by omega
    rw [hzero,pow_zero,one_mul] at hku
    omega
  refine ⟨hprime,I.large hs ho,I.residue hs ho,hk,hu,hku,?_⟩
  intro q hq hd
  by_contra hnot
  have htwo : q≠2 := by rintro rfl; omega
  have hvd : q ∣ p+1 := hku ▸ hd.trans (dvd_mul_left _ _)
  have hqs := I.closed hq htwo hnot hs hvd
  have hsatur := I.avoids hs ho
  have hqv : q ∈ vertices n := Finset.mem_sdiff.mpr ⟨hqs,by
    intro h5
    simp only [five, Finset.mem_insert, Finset.mem_singleton] at h5
    rcases h5 with rfl | rfl | rfl | rfl | rfl <;> tauto⟩
  exact hroot q hqv hvd

/-- The sum of all additional simple reciprocals, with the known charges
at the two special roots removed from the result. -/
theorem forest_budget {n : ℕ} {S : Finset ℕ} (I : ForestInputs n S) (cap : ℕ → ℚ)
    (hcap : ∀ r ∈ roots n, ∀ rest : List ℕ, (r :: rest).IsChain AdmissibleEdge →
      mass (r :: rest) ≤ cap r) :
    ∑ p ∈ simple n \ seven, (1:ℚ)/p ≤
      (∑ r ∈ roots n \ special, cap r) +
        ∑ r ∈ special, (cap r-(1:ℚ)/r) := by
  classical
  have hx (p : ℕ) (hp : p ∈ vertices n \ roots n) :
      ∃ q ∈ vertices n, q ∣ p+1 := by
    obtain ⟨hv,hr⟩ := Finset.mem_sdiff.mp hp
    by_contra! none
    exact hr (Finset.mem_filter.mpr ⟨hv,none⟩)
  let g (p : ℕ) := if h : p ∈ vertices n \ roots n then (hx p h).choose else 0
  have hg (p : ℕ) (hp : p ∈ vertices n \ roots n) :
      g p ∈ vertices n ∧ g p ∣ p+1 := by
    simp only [g, dif_pos hp]
    exact (hx p hp).choose_spec
  have hi : Set.InjOn g ↑(vertices n \ roots n) := by
    intro p hp t ht he
    exact I.unique (mem_vertex (hg p hp).1) (mem_vertex (Finset.sdiff_subset hp))
      (mem_vertex (Finset.sdiff_subset ht)) (hg p hp).2 (he ▸ (hg t ht).2)
  have he (p : ℕ) (hp : p ∈ vertices n \ roots n) : AdmissibleEdge (g p) p := by
    have hns : p ∉ special := fun hm => (Finset.mem_sdiff.mp hp).2 (special_roots I hm)
    have hno : p ∉ seven := (Finset.mem_sdiff.mp (show p ∈ simple n \ seven from
      vertices_without_special n ▸ Finset.mem_sdiff.mpr ⟨Finset.sdiff_subset hp,hns⟩)).2
    obtain ⟨k,hk,hk2,_,(hh|hl),ha⟩ := I.shift (mem_vertex (hg p hp).1)
      (mem_vertex (Finset.sdiff_subset hp)) hno (hg p hp).2
    · exact ⟨hk ▸ Nat.mul_le_mul_right _ hk2, Or.inl (hk ▸ Nat.mul_le_mul_right _ hh)⟩
    · exact ⟨hk ▸ Nat.mul_le_mul_right _ hk2, Or.inr ⟨k,hl,by omega,ha⟩⟩
  have hlt (p : ℕ) (hp : p ∈ vertices n \ roots n) : g p < p := by
    have gg := (Nat.prime_of_mem_primeFactors (mem_simple (mem_vertex (hg p hp).1)).1).two_le
    have hh := (he p hp).1
    omega
  have hm (l : List ℕ) : mass l = (l.map (fun p : ℕ => (1:ℚ)/(p:ℚ))).sum := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      have hc : mass (a::l) = 1/(a:ℚ)+mass l := by simp [mass]
      rw [hc,ih]
      rfl
  have all := root_path_budget (vertices n) (roots n) g AdmissibleEdge
    (fun p => (1:ℚ)/p) cap (roots_subset n) (fun p hp => (hg p hp).1) hi hlt he
    (fun _ => by positivity) (fun r hr l hl => (hm _).symm.le.trans (hcap r hr l hl))
  simpa only [vertices_without_special] using subtract_known_root_charges
    (vertices n) (roots n) special (fun p => (1:ℚ)/p) cap
      (fun _ hp => roots_subset n (special_roots I hp)) (special_roots I) all

end Erdos1052H2Supply.Support

end

/-! ## Component `Erdos1052_H2_Mass` -/

section

/-! Necessary reciprocal mass after the seven compulsory factors have been removed. -/
namespace Erdos1052H2Supply.Support
open Erdos1052PathBudget

theorem required_simple_mass {n z : ℕ} {S : Finset ℕ}
    (perf : ByUnitaryProduct n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hsupp : S = {z,19867,3967}) (hz : 66382 ≤ z)
    (h2 : 64 ≤ padicValNat 2 n) (hs : seven ⊆ simple n) :
    (1887/4196191:ℚ) ≤ (∑ p ∈ simple n \ seven, 1/(p:ℚ)) +
      (1/3967^2 + 1/19867^2 + 1/66382^2 + 1/2^64) := by
  let X (p : ℕ) : ℚ := 1/(p:ℚ)^n.factorization p
  let A := simple n \ seven
  let T := n.primeFactors \ seven
  let U : Finset ℕ := {z,19867,3967,2}
  have h0 (p : ℕ) : 0 ≤ X p := by dsimp [X]; positivity
  have hbase : seven ⊆ n.primeFactors := fun p hp => (mem_simple (hs hp)).1
  have h7 : (∏ p ∈ seven, (1+X p)) = (8388608/4196191:ℚ) := by
    calc
      _ = ∏ p ∈ seven, (1+1/(p:ℚ)) := by
        apply Finset.prod_congr rfl
        intro p hp
        simp [X, (mem_simple (hs hp)).2.2]
      _ = _ := by norm_num [seven, Finset.prod_insert]
  have hr : (8388608/4196191:ℚ) * ∏ p ∈ T, (1+X p) = 2 := by
    rw [← h7,mul_comm,Finset.prod_sdiff hbase]
    exact ratio perf
  have bound := mandatory_mass_lower T X (fun p _ => h0 p) hr
  have sub : T ⊆ A ∪ U := by
    intro p hp
    obtain ⟨hp',hout⟩ := Finset.mem_sdiff.mp hp
    by_cases hbin : p=2
    · subst p
      exact Finset.mem_union_right _ (by simp [U])
    by_cases hmem : p ∈ S
    · rw [hsupp] at hmem
      simp only [Finset.mem_insert,Finset.mem_singleton] at hmem
      rcases hmem with rfl|rfl|rfl <;> exact Finset.mem_union_right _ (by simp [U])
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr
        ⟨simple_of_dvd perf.2.ne' hS (Nat.prime_of_mem_primeFactors hp') hbin
          (Nat.dvd_of_mem_primeFactors hp') hmem,hout⟩)
  have one : (∑ p ∈ A, X p) = ∑ p ∈ A, 1/(p:ℚ) := by
    apply Finset.sum_congr rfl
    intro p hp
    simp [X, (mem_simple (Finset.sdiff_subset hp)).2.2]
  have sU (p : ℕ) (hm : p ∈ S) : X p ≤ 1/(p:ℚ)^2 := by
    have hp := ((hS p).mp hm).1
    have exp := (hp.pow_dvd_iff_le_factorization perf.2.ne').mp ((hS _).mp hm).2.2
    have pos : 0 < (p:ℚ) := by exact_mod_cast hp.pos
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by exact_mod_cast hp.one_lt.le) exp)
  have zS : z ∈ S := by simp [hsupp]
  have rS : 3967 ∈ S := by simp [hsupp]
  have tS : 19867 ∈ S := by simp [hsupp]
  have sz : X z ≤ (1/66382^2:ℚ) := by
    apply (sU z zS).trans
    apply one_div_le_one_div_of_le (by norm_num)
    apply pow_le_pow_left₀ (by norm_num)
    exact_mod_cast hz
  have two : X 2 ≤ (1/2^64:ℚ) := by
    change 1/(2:ℚ)^n.factorization 2 ≤ _
    rw [Nat.factorization_def n Nat.prime_two]
    exact one_div_le_one_div_of_le (by norm_num) (pow_le_pow_right₀ (by norm_num) h2)
  have rest : (∑ p ∈ U, X p) ≤ 1/3967^2 + 1/19867^2 + 1/66382^2 + 1/2^64 := by
    have hn : z ∉ ({19867,3967,2} : Finset ℕ) := by
      simp only [Finset.mem_insert,Finset.mem_singleton]; omega
    change (∑ p ∈ insert z ({19867,3967,2} : Finset ℕ), X p) ≤ _
    rw [Finset.sum_insert hn,Finset.sum_insert (by decide),Finset.sum_insert (by decide),
      Finset.sum_singleton]
    have rr := sU 3967 rS
    have tt := sU 19867 tS
    norm_num at rr tt sz two ⊢
    linarith
  calc
    _ ≤ ∑ p ∈ T, X p := bound
    _ ≤ ∑ p ∈ A ∪ U, X p := Finset.sum_le_sum_of_subset_of_nonneg sub (fun p _ _ => h0 p)
    _ ≤ (∑ p ∈ A, X p) + ∑ p ∈ U, X p := by
      rw [← Finset.sum_union_inter]
      exact le_add_of_nonneg_right (Finset.sum_nonneg (fun p _ => h0 p))
    _ ≤ _ := by rw [one]; exact add_le_add_right rest _

end Erdos1052H2Supply.Support

end

/-! ## Component `Erdos1052_H2_RootBill` -/

section

namespace Erdos1052Certificate

def pathWeight (q : ℕ) : ℚ := min ((cap 3 q : ℚ)/scale) (2/((q:ℚ)-1))

def fiberCost (u : ℕ) : ℕ := (∑ j ∈ Finset.range 12, rootTerm u (2*j+1)) +
  up (3*scale) (2^23*u)

theorem scale_pos : (0:ℚ) < scale := by norm_num [scale]

theorem pathWeight_bound (r : ℕ) (l : List ℕ) (hr : 1 < r)
    (h : (r::l).IsChain AdmissibleEdge) : mass (r::l) ≤ pathWeight r := by
  apply le_min
  · apply (le_div_iff₀ scale_pos).mpr
    simpa only [mul_comm] using path_cap 3 r l hr h
  · exact universal_cap _ hr h

theorem odd_power_two_mod_three (j : ℕ) : 2^(2*j) % 3 = 1 := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [Nat.mul_succ,pow_add,Nat.mul_mod,ih]
    decide

theorem exp_parity {q u k : ℕ} (h : q+1 = 2^k*u) (hq : q%3 = 1) :
    (u%3 = 1 → k%2 = 1) ∧ (u%3 = 2 → k%2 = 0) := by
  have htwo : (2^k*u)%3 = 2 := by omega
  rw [Nat.mul_mod] at htwo
  constructor
  · intro hu
    by_contra! hh
    have he : k = 2*(k/2) := by omega
    have he2 : 2^k%3 = 1 := by conv_lhs => rw [he,odd_power_two_mod_three]
    rw [he2,hu] at htwo
    contradiction
  · intro hu
    by_contra! hh
    have he : k = 2*(k/2)+1 := by omega
    have he2 : 2^k%3 = 2 := by conv_lhs => rw [he,pow_succ,Nat.mul_mod,odd_power_two_mod_three]; rfl
    rw [he2,hu] at htwo
    contradiction

theorem small_fiber {u : ℕ} (Q : Finset ℕ) (k : ℕ → ℕ)
    (hval : ∀ q ∈ Q, q+1 = 2^(k q)*u)
    (hpri : ∀ q ∈ Q, q.Prime ∧ 2223 ≤ q)
    (hodd : ∀ q ∈ Q, k q % 2 = 1) (hk : ∀ q ∈ Q, k q ≤ 23) :
    ∑ q ∈ Q, pathWeight q ≤ ((∑ j ∈ Finset.range 12, rootTerm u (2*j+1) : ℕ):ℚ)/scale := by
  classical
  let f := fun q => k q / 2
  have he (q : ℕ) (hq : q ∈ Q) : 2*(f q)+1 = k q := by
    dsimp [f]
    have := hodd q hq
    omega
  have hi : Set.InjOn f ↑Q := by
    intro q hq p hp hh
    have h1 := he q hq
    rw [hh, he p hp] at h1
    have hv := hval q hq
    rw [←h1, ←hval p hp] at hv
    omega
  have hs : Q.image f ⊆ Finset.range 12 := by
    intro j hj
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hj
    apply Finset.mem_range.mpr
    have := hk q hq
    dsimp [f]
    omega
  have point (q : ℕ) (hq : q ∈ Q) :
      pathWeight q ≤ ((rootTerm u (2*(f q)+1) : ℕ):ℚ)/scale := by
    have hv : 2^(k q)*u-1 = q := by have := hval q hq; omega
    have hh := hpri q hq
    rw [he q hq]
    simp [pathWeight,rootTerm,hv,hh.2,possible_of_large_prime hh.1 hh.2]
  have hs1 := Finset.sum_le_sum point
  rw [← Finset.sum_div] at hs1
  have hmono : (∑ q ∈ Q, rootTerm u (2*(f q)+1)) ≤ ∑ j ∈ Finset.range 12, rootTerm u (2*j+1) := by
    rw [← Finset.sum_image (f:=fun j => rootTerm u (2*j+1)) hi]
    exact Finset.sum_le_sum_of_subset hs
  exact hs1.trans (div_le_div_of_nonneg_right (by exact_mod_cast hmono) scale_pos.le)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1200000 in
theorem combined_ordinary_cost :
    (cap 3 223 - up scale 223) + (cap 3 607 - up scale 607) +
    fiberCost 1 + fiberCost 3967 + fiberCost 19867 = 430293 := by decide +kernel

end Erdos1052Certificate

end

/-! ## Component `Erdos1052_H2_SmoothTail` -/

section

namespace Erdos1052SmoothTail

-- The next two lemmas are reproduced from the project's merged C7 reduction.
-- A finite geometric sum with ratio 1/z is at most z/(z-1).
theorem geom_inv_le {z : ℕ} (hz : 2 ≤ z) (J : Finset ℕ) :
    ∑ j ∈ J, (1 / (z : ℚ)) ^ j ≤ (z : ℚ) / ((z : ℚ) - 1) := by
  have hzq : (2 : ℚ) ≤ z := by exact_mod_cast hz
  have hx0 : (0 : ℚ) ≤ 1 / (z : ℚ) := by positivity
  have hx1 : 1 / (z : ℚ) < 1 := by rw [div_lt_one (by linarith)]; linarith
  obtain ⟨M, hM⟩ : ∃ M, J ⊆ Finset.range M :=
    ⟨J.sup id + 1, fun j hj => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hj))⟩
  calc ∑ j ∈ J, (1 / (z : ℚ)) ^ j ≤ ∑ j ∈ Finset.range M, (1 / (z : ℚ)) ^ j :=
        Finset.sum_le_sum_of_subset_of_nonneg hM (fun j _ _ => pow_nonneg hx0 j)
    _ ≤ (1 / (z : ℚ)) ^ 0 / (1 - 1 / (z : ℚ)) := by
        rw [Finset.range_eq_Ico]; exact geom_sum_Ico_le_of_lt_one hx0 hx1
    _ = (z : ℚ) / ((z : ℚ) - 1) := by
        have hz0 : (z : ℚ) ≠ 0 := by linarith
        have hz1 : (z : ℚ) - 1 ≠ 0 := by linarith
        field_simp

-- The sum of 1/u over a finite set of positive numbers all of whose primes lie in N.
theorem smooth_recip : ∀ (N : Finset ℕ), (∀ z ∈ N, z.Prime) →
    ∀ U : Finset ℕ, (∀ u ∈ U, u ≠ 0 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) →
    ∑ u ∈ U, 1 / (u : ℚ) ≤ ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 1)) := by
  intro N
  induction N using Finset.induction_on with
  | empty =>
    intro _ U hU
    have hsub : U ⊆ {1} := fun u hu => by
      obtain ⟨h0, hr⟩ := hU u hu
      by_contra h1
      have h1' : u ≠ 1 := fun e => h1 (Finset.mem_singleton.mpr e)
      exact absurd (hr _ (Nat.minFac_prime h1') (Nat.minFac_dvd u)) (Finset.notMem_empty _)
    calc ∑ u ∈ U, 1 / (u : ℚ) ≤ ∑ u ∈ ({1} : Finset ℕ), 1 / (u : ℚ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = ∏ z ∈ (∅ : Finset ℕ), ((z : ℚ) / ((z : ℚ) - 1)) := by simp
  | insert z N0 hzN0 ih =>
    intro hN U hU
    have hzp := hN z (Finset.mem_insert_self z N0)
    have hN0 : ∀ z' ∈ N0, z'.Prime := fun z' h' => hN z' (Finset.mem_insert_of_mem h')
    have hφ : ∀ u ∈ U, u / z ^ u.factorization z ≠ 0 ∧
        ∀ r : ℕ, r.Prime → r ∣ u / z ^ u.factorization z → r ∈ N0 := fun u hu => by
      obtain ⟨h0, hr⟩ := hU u hu
      refine ⟨(Nat.ordCompl_pos z h0).ne', fun r hrp hrd => ?_⟩
      rcases Finset.mem_insert.mp (hr r hrp (hrd.trans (Nat.ordCompl_dvd u z))) with rfl | h
      · exact absurd hrd (Nat.not_dvd_ordCompl hrp h0)
      · exact h
    have hmul : ∀ u : ℕ, z ^ u.factorization z * (u / z ^ u.factorization z) = u := fun u =>
      Nat.ordProj_mul_ordCompl_eq_self u z
    obtain ⟨V, hV⟩ : ∃ V : Finset ℕ, V = U.image (fun u => u / z ^ u.factorization z) := ⟨_, rfl⟩
    have hmaps : ∀ u ∈ U, u / z ^ u.factorization z ∈ V := fun u hu => by
      rw [hV]
      exact Finset.mem_image_of_mem _ hu
    have hz2 : (2 : ℚ) ≤ z := by exact_mod_cast hzp.two_le
    have hzq0 : (0 : ℚ) ≤ (z : ℚ) / ((z : ℚ) - 1) := div_nonneg (by linarith) (by linarith)
    have hfib : ∀ v ∈ V, ∑ u ∈ U.filter (fun u => u / z ^ u.factorization z = v), 1 / (u : ℚ) ≤
        (z : ℚ) / ((z : ℚ) - 1) * (1 / (v : ℚ)) := by
      intro v hv
      have hinj : ∀ u1 ∈ U.filter (fun u => u / z ^ u.factorization z = v),
          ∀ u2 ∈ U.filter (fun u => u / z ^ u.factorization z = v),
          u1.factorization z = u2.factorization z → u1 = u2 := fun u1 h1 u2 h2 he => by
        have e1 := hmul u1
        have e2 := hmul u2
        rw [(Finset.mem_filter.mp h1).2] at e1
        rw [(Finset.mem_filter.mp h2).2, ← he] at e2
        exact e1.symm.trans e2
      have hrew : ∑ u ∈ U.filter (fun u => u / z ^ u.factorization z = v), 1 / (u : ℚ) =
          ∑ j ∈ (U.filter (fun u => u / z ^ u.factorization z = v)).image
              (fun u => u.factorization z), 1 / (v : ℚ) * (1 / (z : ℚ)) ^ j := by
        rw [Finset.sum_image hinj]
        refine Finset.sum_congr rfl fun u hu => ?_
        have e1 := hmul u
        rw [(Finset.mem_filter.mp hu).2] at e1
        have e2 : (u : ℚ) = (z : ℚ) ^ u.factorization z * (v : ℚ) := by
          have := congrArg (Nat.cast : ℕ → ℚ) e1
          push_cast at this
          rw [← this]
        rw [e2, one_div_pow, one_div_mul_one_div, mul_comm]
      rw [hrew, ← Finset.mul_sum]
      have hg := geom_inv_le hzp.two_le ((U.filter (fun u => u / z ^ u.factorization z = v)).image
        (fun u => u.factorization z))
      have hv0 : (0 : ℚ) ≤ 1 / (v : ℚ) := by positivity
      calc 1 / (v : ℚ) * ∑ j ∈ (U.filter (fun u => u / z ^ u.factorization z = v)).image
              (fun u => u.factorization z), (1 / (z : ℚ)) ^ j
          ≤ 1 / (v : ℚ) * ((z : ℚ) / ((z : ℚ) - 1)) := mul_le_mul_of_nonneg_left hg hv0
        _ = (z : ℚ) / ((z : ℚ) - 1) * (1 / (v : ℚ)) := by ring
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun u => u / z ^ u.factorization z) (t := V) hmaps]
    refine (Finset.sum_le_sum hfib).trans ?_
    rw [← Finset.mul_sum, Finset.prod_insert hzN0]
    have hV' : ∀ v ∈ V, v ≠ 0 ∧ ∀ r : ℕ, r.Prime → r ∣ v → r ∈ N0 := fun v hv => by
      rw [hV] at hv
      obtain ⟨u0, hu0, rfl⟩ := Finset.mem_image.mp hv
      exact hφ u0 hu0
    exact mul_le_mul_of_nonneg_left (ih hN0 V hV') hzq0


/-- Removing the four known degree-zero and degree-one terms from the finite
Euler-product bound leaves the contribution from degree at least two. -/
theorem smooth_degree_two {z : ℕ} (hz : 66382 ≤ z) (hzp : z.Prime)
    (U : Finset ℕ)
    (hu : ∀ u ∈ U, u ≠ 0 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ ({3967,19867,z} : Finset ℕ))
    (hn1 : 1 ∉ U) (hnR : 3967 ∉ U) (hnP : 19867 ∉ U) (hnz : z ∉ U) :
    ∑ u ∈ U, 1 / (u : ℚ) ≤
      (3967/3966 : ℚ) * (19867/19866) * (66382/66381) -
        1 - 1/3967 - 1/19867 - 1/66382 := by
  classical
  let S : Finset ℕ := {3967,19867,z}
  let J : Finset ℕ := insert 1 (insert 3967 (insert 19867 (insert z U)))
  have zR : z ≠ 3967 := by omega
  have zP : z ≠ 19867 := by omega
  have z1 : z ≠ 1 := by omega
  have hpR : Nat.Prime 3967 := by norm_num
  have hpP : Nat.Prime 19867 := by norm_num
  have hp : ∀ r ∈ S, r.Prime := by
    simp only [S, Finset.mem_insert, Finset.mem_singleton]
    rintro r (rfl|rfl|rfl)
    exacts [hpR, hpP, hzp]
  have hsimple (t : ℕ) (ht : t ∈ S) :
      t ≠ 0 ∧ ∀ r : ℕ, r.Prime → r ∣ t → r ∈ S :=
    ⟨(hp t ht).ne_zero, fun r hr hd => ((Nat.prime_dvd_prime_iff_eq hr (hp t ht)).mp hd) ▸ ht⟩
  have hf : ∀ u ∈ J, u ≠ 0 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ S := by
    intro u hm
    simp only [J, Finset.mem_insert] at hm
    rcases hm with rfl | rfl | rfl | rfl | hm
    · exact ⟨by decide, fun r hr hd => (hr.ne_one (Nat.dvd_one.mp hd)).elim⟩
    · exact hsimple _ (by simp [S])
    · exact hsimple _ (by simp [S])
    · exact hsimple _ (by simp [S])
    · exact hu _ hm
  have hbase := smooth_recip S hp J hf
  have hRz : 3967 ∉ insert 19867 (insert z U) := by simp [Ne.symm zR, hnR]
  have hPz : 19867 ∉ insert z U := by simp [Ne.symm zP, hnP]
  have h1z : 1 ∉ insert 3967 (insert 19867 (insert z U)) := by simp [Ne.symm z1, hn1]
  dsimp only [J] at hbase
  rw [Finset.sum_insert h1z, Finset.sum_insert hRz, Finset.sum_insert hPz, Finset.sum_insert hnz] at hbase
  simp only [S, Finset.prod_insert (show 3967 ∉ ({19867,z} : Finset ℕ) by simp [Ne.symm zR]),
    Finset.prod_insert (show 19867 ∉ ({z} : Finset ℕ) by simp [Ne.symm zP]),
    Finset.prod_singleton, Nat.cast_ofNat, Nat.cast_one, div_one] at hbase
  let A : ℚ := (3967/3966) * (19867/19866)
  have hA : 0 ≤ A-1 := by norm_num [A]
  have zq : (66382 : ℚ) ≤ z := by exact_mod_cast hz
  have z0 : (0:ℚ) < z := by linarith
  have zsub : 0 < (z:ℚ)-1 := by linarith
  have ident (x : ℚ) (hx : 1 < x) :
      A * (x / (x-1)) - 1/x = A + (A-1)/(x-1) + 1/(x*(x-1)) := by
    have h1 : x-1 ≠ 0 := by linarith
    have h0 : x ≠ 0 := by linarith
    field_simp
    ring
  have hmono : A * ((z:ℚ)/((z:ℚ)-1)) - 1/(z:ℚ) ≤
      A * (66382/66381) - 1/66382 := by
    rw [ident z (by linarith)]
    have h2 : (A-1) / ((z:ℚ)-1) ≤ (A-1) / 66381 :=
      div_le_div_of_nonneg_left hA (by norm_num) (by linarith)
    have hxy : (66382:ℚ)*66381 ≤ (z:ℚ)*((z:ℚ)-1) :=
      mul_le_mul zq (by linarith) (by norm_num) z0.le
    have h3 : 1 / ((z:ℚ)*((z:ℚ)-1)) ≤ 1/(66382*66381) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hxy
    calc
      _ ≤ A + (A-1)/66381 + 1/(66382*66381) := by linarith only [h2,h3]
      _ = _ := by norm_num [A]
  norm_num [A] at hmono hbase ⊢
  linarith only [hbase,hmono]

/-- Distinct positive exponents occupy at most the entire binary geometric tail. -/
theorem binary_exponent_sum (Q : Finset ℕ) (k : ℕ → ℕ)
    (hinj : Set.InjOn k ↑Q) (hpos : ∀ q ∈ Q, 1 ≤ k q) :
    ∑ q ∈ Q, (1/2 : ℚ)^(k q) ≤ 1 := by
  let J := Q.image k
  have h0 : 0 ∉ J := by
    intro h
    obtain ⟨q,hq,e⟩ := Finset.mem_image.mp h
    have := hpos q hq
    omega
  have hg := geom_inv_le (z := 2) (by decide) (insert 0 J)
  rw [Finset.sum_insert h0] at hg
  norm_num at hg
  have he : ∑ j ∈ J, (1/2 : ℚ)^j = ∑ q ∈ Q, (1/2 : ℚ)^(k q) := Finset.sum_image hinj
  rw [← he]
  linarith

/-- Reciprocal mass of all endpoint paths in a single high odd-part fiber. -/
theorem binary_smooth_fiber {u : ℕ} (hu : 2100 ≤ u) (Q : Finset ℕ)
    (k : ℕ → ℕ) (hpos : ∀ q ∈ Q, 1 ≤ k q)
    (hval : ∀ q ∈ Q, q + 1 = 2^(k q)*u) :
    ∑ q ∈ Q, 2/((q:ℚ)-1) ≤ (2001/1000:ℚ) * (1/(u:ℚ)) := by
  have huq : (2100:ℚ) ≤ u := by exact_mod_cast hu
  have hu0 : 0 < (u:ℚ) := by linarith
  have hinj : Set.InjOn k ↑Q := by
    intro x hx y hy h
    have h1 := hval x hx
    have h2 := hval y hy
    rw [h] at h1
    omega
  have hmass (q : ℕ) (hq : q ∈ Q) : 2/((q:ℚ)-1) ≤
      (2001/1000:ℚ) * (1/(u:ℚ)) * (1/2:ℚ)^(k q) := by
    have hp : (2:ℕ) ≤ 2^(k q) := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (hpos q hq)
    have hbig := Nat.mul_le_mul hp hu
    have hpow : (q:ℚ)+1 = (2:ℚ)^(k q)*(u:ℚ) := by exact_mod_cast hval q hq
    have hlen : 4200 ≤ q+1 := (hval q hq) ▸ hbig
    have hq0 : (4199:ℚ) ≤ q := by exact_mod_cast (show 4199 ≤ q by omega)
    have hden : 0 < (q:ℚ)-1 := by linarith
    have he : (2001/1000:ℚ) * (1/(u:ℚ)) * (1/2:ℚ)^(k q)
        = (2001/1000:ℚ)/((q:ℚ)+1) := by
      rw [hpow, one_div_pow]
      ring
    rw [he, div_le_div_iff₀ hden (by linarith)]
    linarith
  have his := Finset.sum_le_sum hmass
  rw [← Finset.mul_sum] at his
  have hweight : 0 ≤ (2001/1000:ℚ)*(1/(u:ℚ)) := by positivity
  have hwhole := mul_le_mul_of_nonneg_left (binary_exponent_sum Q k hinj hpos) hweight
  simpa only [mul_one] using his.trans hwhole

/-- Sum over the finitely many actually occurring odd parts. The excluded
degree-zero and degree-one fibers are handled separately. -/
theorem high_root_tail {z : ℕ} (hz : 66382 ≤ z) (hzp : z.Prime)
    (Q : Finset ℕ) (u k : ℕ → ℕ)
    (hpos : ∀ q ∈ Q, 1 ≤ k q) (hval : ∀ q ∈ Q, q+1=2^(k q)*u q)
    (hhigh : ∀ q ∈ Q, 2100 ≤ u q ∧ u q ≠ 3967 ∧ u q ≠ 19867 ∧ u q ≠ z)
    (hsmooth : ∀ q ∈ Q, ∀ s : ℕ, s.Prime → s ∣ u q → s ∈ ({3967,19867,z} : Finset ℕ)) :
    ∑ q ∈ Q, 2/((q:ℚ)-1) ≤ (2001/1000 : ℚ) *
        ((3967/3966) * (19867/19866) * (66382/66381) - 1 - 1/3967 - 1/19867 - 1/66382) := by
  classical
  let U := Q.image u
  have hi (x : ℕ) (hx : x∈U) : 2100 ≤ x ∧ x ≠ 3967 ∧ x ≠ 19867 ∧ x ≠ z := by
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hx
    exact hhigh q hq
  have hS := smooth_degree_two hz hzp U (fun x hx => by
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hx
    exact ⟨by have := (hhigh q hq).1; omega,hsmooth q hq⟩)
    (fun h => by have := (hi _ h).1; omega)
    (fun h => (hi _ h).2.1 rfl) (fun h => (hi _ h).2.2.1 rfl) (fun h => (hi _ h).2.2.2 rfl)
  have hf (x : ℕ) (hx : x ∈ U) :
      ∑ q ∈ Q.filter (fun q => u q = x), 2/((q:ℚ)-1) ≤ (2001/1000:ℚ)*(1/(x:ℚ)) :=
    binary_smooth_fiber (hi _ hx).1 _ k
      (fun q hq => hpos q (Finset.mem_filter.mp hq).1)
      (fun q hq => by
        obtain ⟨h,e⟩ := Finset.mem_filter.mp hq
        rw [←e]
        exact hval q h)
  have ht := Finset.sum_le_sum hf
  rw [← Finset.mul_sum] at ht
  rw [← Finset.sum_fiberwise_of_maps_to (g := u) (t := U) (fun q hq => Finset.mem_image_of_mem _ hq)]
  exact ht.trans (mul_le_mul_of_nonneg_left hS (by norm_num))

/-- The geometric sum over any finite set of distinct exponents starting at m. -/
theorem index_geometric_sum (b m : ℕ) (hb : 2 ≤ b) (Q : Finset ℕ) (k : ℕ → ℕ)
    (hinj : Set.InjOn k ↑Q) (hk : ∀ q ∈ Q, m ≤ k q) :
    ∑ q ∈ Q, (1/(b:ℚ))^(k q) ≤ (1/(b:ℚ))^m * ((b:ℚ)/((b:ℚ)-1)) := by
  let f (q : ℕ) := k q - m
  have hi : Set.InjOn f ↑Q := by
    intro p hp q hq he
    apply hinj hp hq
    dsimp [f] at he
    have hp' := hk p hp
    have hq' := hk q hq
    omega
  have hr (q : ℕ) (hq : q∈Q) :
      (1/(b:ℚ))^(k q) = (1/(b:ℚ))^m * (1/(b:ℚ))^(f q) := by
    rw [←pow_add, show m + f q = k q by dsimp [f]; have := hk q hq; omega]
  rw [Finset.sum_congr rfl hr, ← Finset.mul_sum, ← Finset.sum_image hi]
  exact mul_le_mul_of_nonneg_left (geom_inv_le hb _) (by positivity)

/-- Distinct positions in one fiber have distinct indices. -/
theorem fiber_indices_injective (b u : ℕ) (Q : Finset ℕ) (k : ℕ → ℕ)
    (hval : ∀ q ∈ Q, q+1=b^(k q)*u) : Set.InjOn k ↑Q := by
  intro p hp q hq h
  have a := hval p hp
  have a' := hval q hq
  rw [h] at a
  omega

/-- A uniform tail for positive u and binary exponent strictly above 23. -/
theorem primary_exponent_tail (u : ℕ) (hu : 1 ≤ u) (Q : Finset ℕ) (k : ℕ → ℕ)
    (hk : ∀ q ∈ Q, 24 ≤ k q) (hval : ∀ q ∈ Q, q+1=2^(k q)*u) :
    ∑ q ∈ Q, 2/((q:ℚ)-1) ≤ 3/(2^23*(u:ℚ)) := by
  have hg := index_geometric_sum 2 24 (by decide) Q k (fiber_indices_injective 2 u Q k hval) hk
  norm_num at hg
  have huq : (0:ℚ)<u := by exact_mod_cast hu
  have hcap (q : ℕ) (hq : q∈Q) : 2/((q:ℚ)-1) ≤ (3/(u:ℚ)) * (1/2:ℚ)^(k q) := by
    have hs : 3 ≤ k q := (by decide : 3≤24).trans (hk q hq)
    have hp := Nat.pow_le_pow_right (by decide : 0 < 2) hs
    have hl := Nat.mul_le_mul hp hu
    have ql : 8 ≤ q+1 := (hval q hq) ▸ hl
    have hq' : (7:ℚ) ≤ q := by exact_mod_cast (show 7≤q by omega)
    have he : (q:ℚ)+1 = (2:ℚ)^(k q)*(u:ℚ) := by exact_mod_cast hval q hq
    have hr : (3/(u:ℚ)) * (1/2:ℚ)^(k q) = 3/((q:ℚ)+1) := by
      rw [he, one_div_pow]
      simp [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
    rw [hr, div_le_div_iff₀ (by linarith) (by linarith)]
    linarith
  have ht := Finset.sum_le_sum hcap
  rw [← Finset.mul_sum] at ht
  calc
    _ ≤ _ := ht
    _ ≤ (3/(u:ℚ)) * (1/8388608) := mul_le_mul_of_nonneg_left hg (by positivity)
    _ = _ := by norm_num; ring

/-- The residue-constrained seed fiber starts at exponent 2 and advances by 2. -/
theorem seed_even_fiber {z : ℕ} (hz : 66382 ≤ z) (Q : Finset ℕ) (k : ℕ → ℕ)
    (hpos : ∀ q ∈ Q, 1 ≤ k q) (heven : ∀ q ∈ Q, Even (k q))
    (hval : ∀ q ∈ Q, q+1=2^(k q)*z) :
    ∑ q ∈ Q, 2/((q:ℚ)-1) ≤ 2/(3*(66382-1)) := by
  let j (q : ℕ) := k q/2
  have hk (q : ℕ) (hq : q ∈ Q) : 1 ≤ j q := by
    obtain ⟨m,hm⟩ := heven q hq
    dsimp [j]
    have := hpos q hq
    omega
  have hv (q : ℕ) (hq : q ∈ Q) : q+1 = 4^(j q)*z := by
    rw [hval q hq]
    obtain ⟨m,hm⟩ := heven q hq
    have ee : k q = 2*j q := by dsimp [j]; omega
    rw [ee, pow_mul]
    rfl
  have hm := index_geometric_sum 4 1 (by decide) Q j (fiber_indices_injective 4 z Q j hv) hk
  norm_num at hm
  have hzq : (66382:ℚ) ≤ z := by exact_mod_cast hz
  have hweight : 0 ≤ 2/((z:ℚ)-1) := by apply div_nonneg <;> linarith
  have hcap (q : ℕ) (hq : q∈Q) : 2/((q:ℚ)-1) ≤ (2/((z:ℚ)-1)) * (1/4:ℚ)^(j q) := by
    have hh := Nat.pow_le_pow_right (by decide : 0 < 4) (hk q hq)
    have hp : (4:ℚ) ≤ (4:ℚ)^(j q) := by exact_mod_cast hh
    have eq : (q:ℚ)+1 = (4:ℚ)^(j q)*(z:ℚ) := by exact_mod_cast hv q hq
    have dz : 0 < (z:ℚ)-1 := by linarith
    have d : (4:ℚ)^(j q)*((z:ℚ)-1) ≤ (q:ℚ)-1 := by nlinarith only [eq,hp]
    have d0 : 0 < (4:ℚ)^(j q)*((z:ℚ)-1) := mul_pos (by positivity) dz
    calc
      _ ≤ 2/((4:ℚ)^(j q)*((z:ℚ)-1)) := div_le_div_of_nonneg_left (by norm_num) d0 d
      _ = _ := by rw [one_div_pow]; simp [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
  have ht := Finset.sum_le_sum hcap
  rw [← Finset.mul_sum] at ht
  have hle : 2/((z:ℚ)-1) ≤ 2/(66382-1) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  calc
    _ ≤ _ := ht
    _ ≤ (2/((z:ℚ)-1))*(1/3) := mul_le_mul_of_nonneg_left hm hweight
    _ ≤ (2/(66382-1))*(1/3) := mul_le_mul_of_nonneg_right hle (by norm_num)
    _ = _ := by norm_num

end Erdos1052SmoothTail

end

/-! ## Component `Erdos1052_H2_AllFibers` -/

section

namespace Erdos1052Certificate
open Erdos1052SmoothTail

private theorem weight_sum_le (Q : Finset ℕ) :
    ∑ q ∈ Q, pathWeight q ≤ ∑ q ∈ Q, 2/((q:ℚ)-1) :=
  Finset.sum_le_sum fun _ _ => min_le_right _ _

/-- Both binary-exponent ranges of one of the three principal odd parts. -/
theorem primary_full_fiber {s : ℕ} (hs : s=1 ∨ s=3967 ∨ s=19867)
    (Q : Finset ℕ) (k : ℕ → ℕ)
    (hval : ∀ q ∈ Q, q+1 = 2^(k q)*s)
    (hp : ∀ q ∈ Q, q.Prime ∧ 2223 ≤ q ∧ q%3 = 1) :
    ∑ q ∈ Q, pathWeight q ≤ (fiberCost s : ℚ)/scale := by
  classical
  let L := Q.filter (fun q => k q ≤ 23)
  let H := Q.filter (fun q => ¬ k q ≤ 23)
  have hmod : s%3 = 1 := by rcases hs with h|h|h <;> rw [h]
  have hs1 : 1≤s := by omega
  have low := small_fiber L k
    (fun q hq => hval q (Finset.mem_filter.mp hq).1)
    (fun q hq => ⟨(hp q (Finset.mem_filter.mp hq).1).1,(hp q (Finset.mem_filter.mp hq).1).2.1⟩)
    (fun q hq => ((exp_parity (hval q (Finset.mem_filter.mp hq).1) (hp q (Finset.mem_filter.mp hq).1).2.2).1) hmod)
    (fun q hq => (Finset.mem_filter.mp hq).2)
  have high := (weight_sum_le H).trans (primary_exponent_tail s hs1 H k
    (fun q hq => by have := (Finset.mem_filter.mp hq).2; omega)
    (fun q hq => hval q (Finset.mem_filter.mp hq).1))
  have charge : (3:ℚ)/(2^23*(s:ℚ)) ≤ ↑(up (3*scale) (2^23*s))/(scale:ℚ) := by
    rcases hs with h|h|h <;> rw [h] <;> norm_num [up,scale]
  have e := Finset.sum_filter_add_sum_filter_not Q (fun q => k q ≤ 23) pathWeight
  change (∑ q ∈ L, pathWeight q) + ∑ q ∈ H, pathWeight q = _ at e
  rw [←e]
  unfold fiberCost
  rw [Nat.cast_add,add_div]
  exact add_le_add low (high.trans charge)

/-- All root paths other than the three fixed paths, summed once by odd part. -/
theorem all_fiber_bound {z : ℕ} (hz : 66382 ≤ z) (hzp : z.Prime) (hmodz : z%3=2)
    (Q : Finset ℕ) (u k : ℕ → ℕ)
    (hpri : ∀ q ∈ Q, q.Prime ∧ 2223≤q ∧ q%3=1)
    (hk : ∀ q ∈ Q, 1≤k q) (hval : ∀ q ∈ Q, q+1=2^(k q)*u q)
    (hsmooth : ∀ q ∈ Q, ∀ s : ℕ, s.Prime → s ∣ u q → s ∈ ({3967,19867,z} : Finset ℕ)) :
    ∑ q ∈ Q, pathWeight q ≤
      ((fiberCost 1 + fiberCost 3967 + fiberCost 19867 : ℕ) : ℚ)/scale +
        2/(3*(66382-1)) + smoothBound := by
  classical
  let A : Finset ℕ := {1,3967,19867,z}
  let T := Q.filter (fun q => u q ∈ A)
  let H := Q.filter (fun q => ¬ u q ∈ A)
  let cost (s : ℕ) : ℚ := if s=z then 2/(3*(66382-1)) else (fiberCost s:ℚ)/scale
  have bounded (x : ℕ) (hx : x∈A) :
      ∑ q ∈ T.filter (fun q => u q=x), pathWeight q ≤ cost x := by
    let F := T.filter (fun q => u q=x)
    have hm (q : ℕ) (hq : q∈F) : q∈Q :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
    have hv (q : ℕ) (hq : q∈F) : q+1=2^(k q)*x := by
      rw [hval q (hm q hq),(Finset.mem_filter.mp hq).2]
    by_cases e : x=z
    · subst x
      have h := (weight_sum_le F).trans (seed_even_fiber hz F k (fun q hq => hk q (hm q hq))
        (fun q hq => even_iff_two_dvd.mpr (Nat.dvd_of_mod_eq_zero
          ((exp_parity (hv q hq) (hpri q (hm q hq)).2.2).2 hmodz))) hv)
      simpa [cost] using h
    · have hcase : x=1 ∨ x=3967 ∨ x=19867 := by
        simpa [A, e] using hx
      have h := primary_full_fiber hcase F k hv (fun q hq => hpri q (hm q hq))
      simpa [cost,e] using h
  have low := Finset.sum_le_sum bounded
  have maps (q : ℕ) (hq : q∈T) : u q∈A := (Finset.mem_filter.mp hq).2
  rw [Finset.sum_fiberwise_of_maps_to maps] at low
  have sumcost : ∑ x ∈ A, cost x =
      ((fiberCost 1 + fiberCost 3967 + fiberCost 19867 : ℕ) : ℚ)/scale + 2/(3*(66382-1)) := by
    have h1 : 1 ≠ z := by omega
    have hR : 3967 ≠ z := by omega
    have hP : 19867 ≠ z := by omega
    simp [A, cost, h1, hR, hP, add_div]
    ring
  rw [sumcost] at low
  have hH (q : ℕ) (hq : q∈H) : 2100≤u q ∧ u q≠3967 ∧ u q≠19867 ∧ u q≠z := by
    obtain ⟨hq,hn⟩ := Finset.mem_filter.mp hq
    have ex : u q ≠ 1 ∧ u q ≠ 3967 ∧ u q ≠ 19867 ∧ u q ≠ z := by
      simpa only [A,Finset.mem_insert,Finset.mem_singleton,not_or] using hn
    have hv : u q ≠ 0 := by
      intro e
      have := hval q hq
      rw [e,mul_zero] at this
      omega
    have hmf := hsmooth q hq (u q).minFac (Nat.minFac_prime ex.1) (Nat.minFac_dvd _)
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hv) (Nat.minFac_dvd (u q))
    simp only [Finset.mem_insert,Finset.mem_singleton] at hmf
    exact ⟨by omega, ex.2⟩
  have high : ∑ q ∈ H, pathWeight q ≤ smoothBound :=
    (weight_sum_le H).trans (high_root_tail hz hzp H u k
      (fun q hq => hk q (Finset.mem_filter.mp hq).1)
      (fun q hq => hval q (Finset.mem_filter.mp hq).1) hH
      (fun q hq => hsmooth q (Finset.mem_filter.mp hq).1))
  have hsplit := Finset.sum_filter_add_sum_filter_not Q (fun q => u q∈A) pathWeight
  change (∑ q ∈ T, pathWeight q) + ∑ q ∈ H, pathWeight q = _ at hsplit
  rw [←hsplit]
  exact add_le_add low high

end Erdos1052Certificate

end

/-! ## Component `Erdos1052_H2_Conclusion` -/

section

/-! Exclusion of the positive-19867 subcase of the H2 statement in #55857. -/
namespace Erdos1052H2Supply.Support
open Erdos1052Certificate

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1200000 in
private theorem endpoint_numbers :
    cap 3 223 = 4486323 ∧ cap 3 607 = 1705398 ∧
    fiberCost 1 = 194563 ∧ fiberCost 3967 = 150465 ∧ fiberCost 19867 = 25296 := by
  decide +kernel

theorem special_path_bound : (∑ r ∈ special, (pathWeight r - (1:ℚ)/r)) ≤
    (4486323/10^9 - 1/223 + (1705398/10^9 - 1/607) : ℚ) := by
  rw [special,Finset.sum_pair (by decide : 223 ≠ 607)]
  have h1 : pathWeight 223 ≤ (cap 3 223 : ℚ)/scale := min_le_left _ _
  have h2 : pathWeight 607 ≤ (cap 3 607 : ℚ)/scale := min_le_left _ _
  rw [endpoint_numbers.1] at h1
  rw [endpoint_numbers.2.1] at h2
  norm_num [scale] at h1 h2 ⊢
  linarith

theorem simple_mass_upper {n : ℕ} {S : Finset ℕ} (I : ForestInputs n S)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) :
    (∑ p ∈ simple n \ seven, (1:ℚ)/p) +
      (1/3967^2 + 1/19867^2 + 1/66382^2 + 1/2^64) ≤ (441:ℚ)/1000000 := by
  obtain ⟨z,hs,hmod,hz⟩ := I.support
  have hz' : z.Prime := ((hS z).mp (hs ▸ (by simp))).1
  have gb := forest_budget I pathWeight (fun r hr l hl =>
    pathWeight_bound r l
      (Nat.prime_of_mem_primeFactors (mem_simple (mem_vertex (roots_subset n hr))).1).one_lt hl)
  let Q := roots n \ special
  have dat := fun q (hq : q ∈ Q) => root_data I hq
  have bill := all_fiber_bound hz hz' hmod Q rootOddPart rootIndex
    (fun q hq => ⟨(dat q hq).1,(dat q hq).2.1,(dat q hq).2.2.1⟩)
    (fun q hq => (dat q hq).2.2.2.1)
    (fun q hq => (dat q hq).2.2.2.2.2.1)
    (fun q hq s hs' hd => by
      have h := (dat q hq).2.2.2.2.2.2 s hs' hd
      simpa only [hs,Finset.mem_insert,Finset.mem_singleton,or_comm,or_left_comm,or_assoc] using h)
  obtain ⟨_,_,h1,h3967,h19867⟩ := endpoint_numbers
  rw [h1,h3967,h19867] at bill
  have hh := special_path_bound
  dsimp only [Q] at bill
  have together := gb.trans (add_le_add bill hh)
  norm_num [scale,smoothBound] at together ⊢
  linarith only [together]

theorem impossible_forest {n : ℕ} {S : Finset ℕ} (perf : ByUnitaryProduct n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) (I : ForestInputs n S) : False := by
  obtain ⟨z,hs,_,hz⟩ := I.support
  have low := required_simple_mass perf hS hs hz I.binary I.seven_mem
  have high := simple_mass_upper I hS
  exact (by norm_num : ¬ (1887/4196191 : ℚ) ≤ 441/1000000) (low.trans high)

theorem not_dvd_19867_of_h2 {n : ℕ} {S : Finset ℕ}
    (perf : ByUnitaryProduct n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hadm : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hcap : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n)
    (h31 : 31 ∣ n) (h223 : 223 ∣ n) (h607 : 607 ∣ n)
    (hN : ∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z))
    (h16 : 16 ∣ padicValNat 2 n) (h64 : padicValNat 2 n % 64 ≠ 32)
    (hsmall : ∀ q : ℕ, q.Prime → q ∣ n → q < 152 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31)
    (h991 : ¬ 991 ∣ n) (hx : 3967 ∈ S)
    (hgap : ∀ z ∈ S, z ≠ 3967 → 7756 ≤ z ∧
      (3 ≤ S.card → 15292 ≤ z) ∧ (4 ≤ S.card → 50003 ≤ z))
    (h31source : ∀ q ∈ n.primeFactors, q ≠ 3967 → ¬ 31 ∣ 1 + q ^ n.factorization q)
    : ¬ 19867 ∣ n := by
  intro hu
  exact impossible_forest perf hS (inputs_of_h2 perf hS hadm hcap h3 h5 h7 h19
    h31 h223 h607 hN h16 h64 hsmall h991 hx hgap h31source hu)

end Erdos1052H2Supply.Support

end

end

/-! ## Component `FourBudget` -/

section

/-! Aggregate capacity of all odd parts other than 1 and 3967 for four repeaters. -/
namespace Erdos1052Four
open Erdos1052H2Supply.Support Erdos1052Certificate Erdos1052SmoothTail Erdos1052PathBudget

private theorem prod_budget (T : Finset ℕ) (x w : ℕ → ℚ)
    (hx : ∀ p∈T, 0 ≤ x p) (hw : ∀ p∈T, 1+x p ≤ w p) :
    1+∑ p∈T, x p ≤ ∏ p∈T, w p := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert p T hp ih =>
    have xp := hx p (Finset.mem_insert_self _ _)
    have wp := hw p (Finset.mem_insert_self _ _)
    have xt := fun q (h : q∈T) => hx q (Finset.mem_insert_of_mem h)
    have prev := ih xt (fun q h => hw q (Finset.mem_insert_of_mem h))
    have s0 := Finset.sum_nonneg xt
    rw [Finset.sum_insert hp,Finset.prod_insert hp]
    calc
      _ ≤ (1+x p)*(1+∑ q∈T, x q) := by nlinarith [mul_nonneg xp s0]
      _ ≤ _ := mul_le_mul wp prev (by linarith) (by linarith)

theorem residue_capacity (S : Finset ℕ) (hR : 3967∈S) (hmin : ∀ p∈S, 3967≤p)
    (hc : S.card=4)
    (hcap : ∏ p∈S, (((p:ℚ)+1)/((p:ℚ)-2-(S.card:ℚ))) ≤ 2101/2097) :
    (∏ p∈S, (p:ℚ)/((p:ℚ)-1)) - 1 - 1/3967 ≤ (20072:ℚ)/10^9 := by
  classical
  let T := S.erase 3967
  let x := fun p : ℕ => (1:ℚ)/((p:ℚ)-1)
  let w := fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-6)
  have hb (p : ℕ) (hp : p∈T) : (3967:ℚ) ≤ p := by exact_mod_cast hmin p (Finset.mem_erase.mp hp).2
  have xn (p : ℕ) (hp : p∈T) : 0≤x p := by dsimp [x]; exact div_nonneg (by norm_num) (by linarith [hb p hp])
  have wb (p : ℕ) (hp : p∈T) : 1 + 7*x p ≤ w p := by
    dsimp [x,w]
    have H := hb p hp
    have d1 : 0 < (p:ℚ)-1 := by linarith
    have d2 : 0 < (p:ℚ)-6 := by linarith
    field_simp
    linarith
  have ww := prod_budget T (fun p => 7*x p) w (fun p h => mul_nonneg (by norm_num) (xn p h)) wb
  rw [←Finset.mul_sum] at ww
  have cap' : (∏ p∈S,w p) ≤ 2101/2097 := by
    simpa only [hc,Nat.cast_ofNat,sub_sub,show (2:ℚ)+4=6 by norm_num,w] using hcap
  have prodw := Finset.mul_prod_erase S w hR
  change w 3967*(∏ p∈T, w p) = _ at prodw
  rw [←prodw] at cap'
  rw [show w 3967 = (3968/3961:ℚ) by norm_num [w]] at cap'
  have xs : ∑ p∈T, x p ≤ (20002:ℚ)/10^9 := by linarith only [ww,cap']
  have pw := product_times_one_sub_sum_le_one T x xn
  have pp : 0 ≤ ∏ p∈T,(1+x p) :=
    Finset.prod_nonneg (fun p h => by linarith [xn p h])
  have psmall : (∏ p∈T,(1+x p))*(1-20002/10^9) ≤ (1:ℚ) :=
    (mul_le_mul_of_nonneg_left (sub_le_sub_left xs _) pp).trans pw
  have eq : (∏ p∈T, (p:ℚ)/((p:ℚ)-1)) = ∏ p∈T,(1+x p) := by
    apply Finset.prod_congr rfl
    intro p hp
    dsimp [x]
    have ne : (p:ℚ)-1≠0 := by linarith [hb p hp]
    field_simp
    ring
  have cut := Finset.mul_prod_erase S (fun p : ℕ => (p:ℚ)/((p:ℚ)-1)) hR
  rw [←cut]
  change ((3967:ℕ):ℚ)/(((3967:ℕ):ℚ)-1)*(∏ p∈T,(p:ℚ)/((p:ℚ)-1))-1-1/3967≤_
  rw [eq]
  linarith only [psmall]

theorem other_oddparts (S U : Finset ℕ) (hs : ∀ p∈S, p.Prime) (hR : 3967∈S)
    (hmin : ∀ p∈S,3967≤p) (hc : S.card=4)
    (hcap : ∏ p∈S, (((p:ℚ)+1)/((p:ℚ)-2-(S.card:ℚ))) ≤ 2101/2097)
    (hodd : ∀ u∈U, u≠0 ∧ ∀ s : ℕ, s.Prime → s ∣ u → s∈S)
    (h1 : 1∉U) (h3967 : 3967∉U) :
    ∑ u∈U, (1:ℚ)/u ≤ 20072/10^9 := by
  classical
  have J := smooth_recip S hs (insert 1 (insert 3967 U)) (by
    intro u hu
    simp only [Finset.mem_insert] at hu
    rcases hu with rfl|rfl|hm
    · exact ⟨by decide,fun p h d => False.elim (h.ne_one (Nat.dvd_one.mp d))⟩
    · exact ⟨by decide,fun p hp d => ((Nat.prime_dvd_prime_iff_eq hp (hs 3967 hR)).mp d) ▸ hR⟩
    · exact hodd u hm)
  rw [Finset.sum_insert (by simp [h1]),Finset.sum_insert h3967] at J
  have E := residue_capacity S hR hmin hc hcap
  norm_num at J E ⊢
  linarith

end Erdos1052Four

end

/-! ## Component `Erdos1052_H2_GeneralForest` -/

section

/-! The simple-prime forest and the residual mass when exactly two odd primes
occur with exponent at least two. The finite path arguments below use the
graph definitions and cap certificates of the 19867 exclusion. -/

namespace Erdos1052H2Two

open Erdos1052H2Supply Erdos1052H2Supply.Support Erdos1052Certificate Erdos1052PathBudget

set_option maxRecDepth 12000 in
structure SimpleGraphInputs (n : ℕ) (S : Finset ℕ) : Prop where
  seven_mem : seven ⊆ simple n
  ratio : ∏ p ∈ n.primeFactors, (1 + 1 / (p : ℚ) ^ n.factorization p) = 2
  large : ∀ {p}, p ∈ simple n → p ∉ seven → 2223 ≤ p
  residue : ∀ {p}, p ∈ simple n → p ∉ seven → p%3=1
  unique : ∀ {c p q}, c ∈ simple n → p ∈ simple n → q ∈ simple n →
    c ∣ p+1 → c ∣ q+1 → p=q
  closed : ∀ {c p}, c.Prime → c≠2 → c ∉ S → p ∈ simple n → c ∣ p+1 → c ∈ simple n
  avoids : ∀ {p}, p ∈ simple n → p ∉ seven →
    ¬ 3 ∣ p+1 ∧ ¬ 5 ∣ p+1 ∧ ¬ 7 ∣ p+1 ∧ ¬ 19 ∣ p+1 ∧ ¬ 31 ∣ p+1
  shift : ∀ {r p}, r ∈ simple n → p ∈ simple n → p ∉ seven → r ∣ p+1 →
    ∃ k, p+1=k*r ∧ 2≤k ∧ k%3=2 ∧ (4446≤k ∨ k ∈ multipliers) ∧ admissibleMultiplier r k = true


set_option maxRecDepth 12000 in
/-- All forest constraints that hold regardless of the number of repeated primes. -/
theorem simple_graph_inputs_of_h2 {n : ℕ} {S : Finset ℕ}
    (perf : ByUnitaryProduct n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n)
    (h31 : 31 ∣ n) (h223 : 223 ∣ n) (h607 : 607 ∣ n)
    (hx : 3967 ∈ S)
    (hgap : ∀ z ∈ S, z ≠ 3967 → 7756 ≤ z)
    (h31source : ∀ q ∈ n.primeFactors, q ≠ 3967 → ¬ 31 ∣ 1 + q ^ n.factorization q) :
    SimpleGraphInputs n S := by
  have hs := seven_mem perf.2.ne' hS hgap h3 h5 h7 h19 h31 h223 h607
  have hr := ((hS _).mp hx).1.pow_dvd_iff_le_factorization perf.2.ne' |>.mp ((hS _).mp hx).2.2
  have hrne : n.factorization 3967 ≠ 1 := by clear * - hr; omega
  refine ⟨hs,ratio perf,fun hp ho => simple_lower perf hs hp ho,?_,
    fun hc hp hq => source_unique perf hc hp hq,
    fun hc h2 hn hp hd => factor_closed perf hS hc h2 hn hp hd,
    fun hp ho => saturated perf hs hrne h31source hp ho,
    fun hr' hp ho hd => edge_admitted perf hs hS hgap hrne h31source hr' hp ho hd⟩
  intro p hp ho
  have b := simple_lower perf hs hp ho
  exact simple_mod_three perf hs hp (by clear * - b; omega) (by clear * - b; omega)

set_option maxRecDepth 12000 in
theorem simple_graph_of_h2 {n : ℕ} {S : Finset ℕ}
    (perf : ByUnitaryProduct n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hs : seven ⊆ simple n) (hx : 3967 ∈ S)
    (hgap : ∀ z ∈ S, z ≠ 3967 → 7756 ≤ z)
    (h31source : ∀ q ∈ n.primeFactors, q ≠ 3967 → ¬ 31 ∣ 1 + q ^ n.factorization q) :
    SimpleGraphInputs n S := by
  have hd (p : ℕ) (hp : p ∈ seven) : p ∣ n :=
    Nat.dvd_of_mem_primeFactors (mem_simple (hs hp)).1
  exact simple_graph_inputs_of_h2 perf hS (hd 3 (by decide)) (hd 5 (by decide))
    (hd 7 (by decide)) (hd 19 (by decide)) (hd 31 (by decide)) (hd 223 (by decide))
    (hd 607 (by decide)) hx hgap h31source

set_option maxRecDepth 12000 in
private theorem generic_vertex_cases {n p : ℕ} {S : Finset ℕ} (I : SimpleGraphInputs n S)
    (hp : p ∈ vertices n) : p=223 ∨ p=607 ∨ 2223≤p := by
  by_cases hh : p ∈ special
  · simp only [special, Finset.mem_insert, Finset.mem_singleton] at hh
    tauto
  · exact Or.inr (Or.inr (I.large (mem_vertex hp)
      ((Finset.mem_sdiff.mp ((vertices_without_special n) ▸ Finset.mem_sdiff.mpr ⟨hp,hh⟩)).2)))

set_option maxRecDepth 12000 in
theorem generic_special_roots {n : ℕ} {S : Finset ℕ} (I : SimpleGraphInputs n S) : special ⊆ roots n := by
  intro p hp
  have hs : special ⊆ seven := by decide
  have hv : p ∈ vertices n := Finset.mem_sdiff.mpr ⟨I.seven_mem (hs hp), by
    simp only [special, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> decide⟩
  apply Finset.mem_filter.mpr
  refine ⟨hv,?_⟩
  intro q hq hd
  have hl := Nat.le_of_dvd (by omega : 0 < p+1) hd
  have cs := generic_vertex_cases I hq
  simp only [special, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl
  all_goals rcases cs with rfl | rfl | hbig
  all_goals norm_num at hd
  all_goals omega

set_option maxRecDepth 12000 in
theorem generic_root_data {n p : ℕ} {S : Finset ℕ} (I : SimpleGraphInputs n S)
    (hp : p ∈ roots n \ special) :
    p.Prime ∧ 2223 ≤ p ∧ p%3=1 ∧ 1 ≤ rootIndex p ∧ Odd (rootOddPart p) ∧
      p+1 = 2^(rootIndex p)*rootOddPart p ∧
      ∀ q, q.Prime → q ∣ rootOddPart p → q ∈ S := by
  obtain ⟨hr, hx⟩ := Finset.mem_sdiff.mp hp
  obtain ⟨hv,hroot⟩ := Finset.mem_filter.mp hr
  have ho : p ∉ seven := (Finset.mem_sdiff.mp
    (show p ∈ simple n \ seven from vertices_without_special n ▸ Finset.mem_sdiff.mpr ⟨hv,hx⟩)).2
  have hs := mem_vertex hv
  obtain ⟨hm, he, _⟩ := mem_simple hs
  have hprime := Nat.prime_of_mem_primeFactors hm
  have hodd := Nat.odd_iff.mp (hprime.odd_of_ne_two he)
  obtain ⟨hu,hku⟩ := root_split p
  have hu' := Nat.odd_iff.mp hu
  have hk : 1 ≤ rootIndex p := by
    by_contra! h
    have hzero : rootIndex p = 0 := by omega
    rw [hzero,pow_zero,one_mul] at hku
    omega
  refine ⟨hprime,I.large hs ho,I.residue hs ho,hk,hu,hku,?_⟩
  intro q hq hd
  by_contra hnot
  have htwo : q≠2 := by rintro rfl; omega
  have hvd : q ∣ p+1 := hku ▸ hd.trans (dvd_mul_left _ _)
  have hqs := I.closed hq htwo hnot hs hvd
  have hsatur := I.avoids hs ho
  have hqv : q ∈ vertices n := Finset.mem_sdiff.mpr ⟨hqs,by
    intro h5
    simp only [five, Finset.mem_insert, Finset.mem_singleton] at h5
    rcases h5 with rfl | rfl | rfl | rfl | rfl <;> tauto⟩
  exact hroot q hqv hvd

set_option maxRecDepth 12000 in
/-- The sum of all additional simple reciprocals, with the known charges
at the two special roots removed from the result. -/
theorem generic_forest_budget {n : ℕ} {S : Finset ℕ} (I : SimpleGraphInputs n S) (cap : ℕ → ℚ)
    (hcap : ∀ r ∈ roots n, ∀ rest : List ℕ, (r :: rest).IsChain AdmissibleEdge →
      mass (r :: rest) ≤ cap r) :
    ∑ p ∈ simple n \ seven, (1:ℚ)/p ≤
      (∑ r ∈ roots n \ special, cap r) +
        ∑ r ∈ special, (cap r-(1:ℚ)/r) := by
  classical
  have hx (p : ℕ) (hp : p ∈ vertices n \ roots n) :
      ∃ q ∈ vertices n, q ∣ p+1 := by
    obtain ⟨hv,hr⟩ := Finset.mem_sdiff.mp hp
    by_contra! none
    exact hr (Finset.mem_filter.mpr ⟨hv,none⟩)
  let g (p : ℕ) := if h : p ∈ vertices n \ roots n then (hx p h).choose else 0
  have hg (p : ℕ) (hp : p ∈ vertices n \ roots n) :
      g p ∈ vertices n ∧ g p ∣ p+1 := by
    simp only [g, dif_pos hp]
    exact (hx p hp).choose_spec
  have hi : Set.InjOn g ↑(vertices n \ roots n) := by
    intro p hp t ht he
    exact I.unique (mem_vertex (hg p hp).1) (mem_vertex (Finset.sdiff_subset hp))
      (mem_vertex (Finset.sdiff_subset ht)) (hg p hp).2 (he ▸ (hg t ht).2)
  have he (p : ℕ) (hp : p ∈ vertices n \ roots n) : AdmissibleEdge (g p) p := by
    have hns : p ∉ special := fun hm => (Finset.mem_sdiff.mp hp).2 (generic_special_roots I hm)
    have hno : p ∉ seven := (Finset.mem_sdiff.mp (show p ∈ simple n \ seven from
      vertices_without_special n ▸ Finset.mem_sdiff.mpr ⟨Finset.sdiff_subset hp,hns⟩)).2
    obtain ⟨k,hk,hk2,_,(hh|hl),ha⟩ := I.shift (mem_vertex (hg p hp).1)
      (mem_vertex (Finset.sdiff_subset hp)) hno (hg p hp).2
    · exact ⟨hk ▸ Nat.mul_le_mul_right _ hk2, Or.inl (hk ▸ Nat.mul_le_mul_right _ hh)⟩
    · exact ⟨hk ▸ Nat.mul_le_mul_right _ hk2, Or.inr ⟨k,hl,by omega,ha⟩⟩
  have hlt (p : ℕ) (hp : p ∈ vertices n \ roots n) : g p < p := by
    have gg := (Nat.prime_of_mem_primeFactors (mem_simple (mem_vertex (hg p hp).1)).1).two_le
    have hh := (he p hp).1
    omega
  have hm (l : List ℕ) : mass l = (l.map (fun p : ℕ => (1:ℚ)/(p:ℚ))).sum := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      have hc : mass (a::l) = 1/(a:ℚ)+mass l := by simp [mass]
      rw [hc,ih]
      rfl
  have all := root_path_budget (vertices n) (roots n) g AdmissibleEdge
    (fun p => (1:ℚ)/p) cap (roots_subset n) (fun p hp => (hg p hp).1) hi hlt he
    (fun _ => by positivity) (fun r hr l hl => (hm _).symm.le.trans (hcap r hr l hl))
  simpa only [vertices_without_special] using subtract_known_root_charges
    (vertices n) (roots n) special (fun p => (1:ℚ)/p) cap
      (fun _ hp => roots_subset n (generic_special_roots I hp)) (generic_special_roots I) all

set_option maxRecDepth 12000 in
theorem generic_required_mass {n : ℕ} {S : Finset ℕ}
    (perf : ByUnitaryProduct n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hs : seven ⊆ simple n) :
    (1887/4196191:ℚ) ≤ (∑ p ∈ simple n \ seven, 1/(p:ℚ)) +
      ((1:ℚ)/2^(padicValNat 2 n) + ∑ p ∈ S, 1/(p:ℚ)^2) := by
  let X (p : ℕ) : ℚ := 1/(p:ℚ)^n.factorization p
  let A := simple n \ seven
  let T := n.primeFactors \ seven
  let U : Finset ℕ := insert 2 S
  have h0 (p : ℕ) : 0 ≤ X p := by dsimp [X]; positivity
  have hbase : seven ⊆ n.primeFactors := fun p hp => (mem_simple (hs hp)).1
  have h7 : (∏ p ∈ seven, (1+X p)) = (8388608/4196191:ℚ) := by
    calc
      _ = ∏ p ∈ seven, (1+1/(p:ℚ)) := by
        apply Finset.prod_congr rfl
        intro p hp
        simp [X, (mem_simple (hs hp)).2.2]
      _ = _ := by norm_num [seven, Finset.prod_insert]
  have hr : (8388608/4196191:ℚ) * ∏ p ∈ T, (1+X p) = 2 := by
    rw [← h7,mul_comm,Finset.prod_sdiff hbase]
    exact ratio perf
  have bound := mandatory_mass_lower T X (fun p _ => h0 p) hr
  have sub : T ⊆ A ∪ U := by
    intro p hp
    obtain ⟨hp',hout⟩ := Finset.mem_sdiff.mp hp
    by_cases hbin : p=2
    · subst p
      exact Finset.mem_union_right _ (by simp [U])
    by_cases hmem : p ∈ S
    · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem hmem)
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr
        ⟨simple_of_dvd perf.2.ne' hS (Nat.prime_of_mem_primeFactors hp') hbin
          (Nat.dvd_of_mem_primeFactors hp') hmem,hout⟩)
  have one : (∑ p ∈ A, X p) = ∑ p ∈ A, 1/(p:ℚ) := by
    apply Finset.sum_congr rfl
    intro p hp
    simp [X, (mem_simple (Finset.sdiff_subset hp)).2.2]
  have sU (p : ℕ) (hm : p ∈ S) : X p ≤ 1/(p:ℚ)^2 := by
    have hp := ((hS p).mp hm).1
    have exp := (hp.pow_dvd_iff_le_factorization perf.2.ne').mp ((hS _).mp hm).2.2
    have pos : 0 < (p:ℚ) := by exact_mod_cast hp.pos
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by exact_mod_cast hp.one_lt.le) exp)
  have htwo : 2 ∉ S := fun hp => ((hS 2).mp hp).2.1 rfl
  have rest : (∑ p ∈ U, X p) ≤ (1:ℚ)/2^(padicValNat 2 n) + ∑ p ∈ S, 1/(p:ℚ)^2 := by
    change (∑ p ∈ insert 2 S, X p) ≤ _
    rw [Finset.sum_insert htwo]
    have eqtwo : X 2 = (1:ℚ)/2^(padicValNat 2 n) := by simp [X,Nat.factorization_def n Nat.prime_two]
    rw [eqtwo]
    exact add_le_add_right (Finset.sum_le_sum sU) _
  calc
    _ ≤ ∑ p ∈ T, X p := bound
    _ ≤ ∑ p ∈ A ∪ U, X p := Finset.sum_le_sum_of_subset_of_nonneg sub (fun p _ _ => h0 p)
    _ ≤ (∑ p ∈ A, X p) + ∑ p ∈ U, X p := by
      rw [← Finset.sum_union_inter]
      exact le_add_of_nonneg_right (Finset.sum_nonneg (fun p _ => h0 p))
    _ ≤ _ := by rw [one]; exact add_le_add_right rest _

end Erdos1052H2Two

end

/-! ## Component `BinaryMass` -/

section

/-! Binary and repeated-prime contributions under the hypotheses of #55857. -/
namespace Erdos1052H2Two
open Erdos1052H2Supply Erdos1052H2Supply.Support Erdos1052PathBudget

theorem binary_lower {n : ℕ} (perf : ByUnitaryProduct n) (hs : seven ⊆ simple n) :
    22 ≤ padicValNat 2 n := by
  have sub : seven ⊆ n.primeFactors := fun p hp => (mem_simple (hs hp)).1
  have h := Finset.prod_dvd_prod_of_subset _ _ (fun p => 1+p^n.factorization p) sub
  rw [perf.1] at h
  have prod : (∏ p ∈ seven, (1+p^n.factorization p)) = ∏ p ∈ seven, (1+p) := by
    exact Finset.prod_congr rfl (fun p hp => by rw [(mem_simple (hs hp)).2.2, pow_one])
  rw [prod] at h
  have d : 2^23 ∣ 2*n := (by decide : 2^23 ∣ ∏ p ∈ seven, (1+p)).trans h
  have d' : 2^22 ∣ n := by omega
  have b := (Nat.prime_two.pow_dvd_iff_le_factorization perf.2.ne').mp d'
  rwa [Nat.factorization_def n Nat.prime_two] at b

theorem binary_at_least_48 {n : ℕ} (perf : ByUnitaryProduct n) (hs : seven ⊆ simple n)
    (h16 : 16 ∣ padicValNat 2 n) (h64 : padicValNat 2 n % 64 ≠ 32) : 48 ≤ padicValNat 2 n := by
  have b := binary_lower perf hs
  omega

theorem mass_needed {n : ℕ} {S : Finset ℕ}
    (perf : ByUnitaryProduct n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hs : seven ⊆ simple n) (hbound : ∀ p ∈ S, 3967 ≤ p)
    (hc : S.card ≤ 4) (hbin : 32 ≤ padicValNat 2 n) :
    (1887/4196191:ℚ) ≤ (∑ p ∈ simple n \ seven, (1:ℚ)/p) + (4/3967^2 + 1/2^32) := by
  let X (p : ℕ) : ℚ := 1/(p:ℚ)^n.factorization p
  let A := simple n \ seven
  let T := n.primeFactors \ seven
  have h0 (p : ℕ) : 0 ≤ X p := by dsimp [X]; positivity
  have hbase : seven ⊆ n.primeFactors := fun p hp => (mem_simple (hs hp)).1
  have h7 : (∏ p ∈ seven, (1+X p)) = (8388608/4196191:ℚ) := by
    calc
      _ = ∏ p ∈ seven, (1+1/(p:ℚ)) := by
        exact Finset.prod_congr rfl (fun p hp => by simp [X,(mem_simple (hs hp)).2.2])
      _ = _ := by norm_num [seven,Finset.prod_insert]
  have hr : (8388608/4196191:ℚ) * ∏ p ∈ T, (1+X p) = 2 := by
    rw [←h7,mul_comm,Finset.prod_sdiff hbase]
    exact ratio perf
  have bound := mandatory_mass_lower T X (fun p _ => h0 p) hr
  have sub : T ⊆ A ∪ insert 2 S := by
    intro p hp
    obtain ⟨hin,hout⟩ := Finset.mem_sdiff.mp hp
    by_cases h2 : p=2
    · exact Finset.mem_union_right _ (Finset.mem_insert.mpr (Or.inl h2))
    by_cases hm : p∈S
    · exact Finset.mem_union_right _ (Finset.mem_insert.mpr (Or.inr hm))
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨simple_of_dvd perf.2.ne' hS
        (Nat.prime_of_mem_primeFactors hin) h2 (Nat.dvd_of_mem_primeFactors hin) hm,hout⟩)
  have hone : (∑ p ∈ A, X p) = ∑ p ∈ A, (1:ℚ)/p :=
    Finset.sum_congr rfl (fun p hp => by simp [X, (mem_simple (Finset.sdiff_subset hp)).2.2])
  have two : X 2 ≤ (1/2^32:ℚ) := by
    change 1/(2:ℚ)^n.factorization 2 ≤ _
    rw [Nat.factorization_def n Nat.prime_two]
    exact one_div_le_one_div_of_le (by norm_num) (pow_le_pow_right₀ (by norm_num) hbin)
  have sterm (p : ℕ) (hp : p∈S) : X p ≤ (1/3967^2:ℚ) := by
    have pp := ((hS _).mp hp).1
    have e := (pp.pow_dvd_iff_le_factorization perf.2.ne').mp ((hS _).mp hp).2.2
    apply one_div_le_one_div_of_le (by norm_num)
    calc
      (3967:ℚ)^2 ≤ (p:ℚ)^2 := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hbound p hp) _
      _ ≤ (p:ℚ)^n.factorization p := pow_le_pow_right₀ (by exact_mod_cast pp.one_lt.le) e
  have ss := Finset.sum_le_sum sterm
  have cr : (S.card : ℚ) ≤ 4 := by exact_mod_cast hc
  have nb : 2 ∉ S := fun h => ((hS 2).mp h).2.1 rfl
  rw [Finset.sum_const,nsmul_eq_mul] at ss
  calc
    _ ≤ ∑ p ∈ T, X p := bound
    _ ≤ ∑ p ∈ A ∪ insert 2 S, X p := Finset.sum_le_sum_of_subset_of_nonneg sub (fun p _ _ => h0 p)
    _ ≤ (∑ p ∈ A, X p) + ∑ p ∈ insert 2 S, X p := by
      rw [←Finset.sum_union_inter]
      exact le_add_of_nonneg_right (Finset.sum_nonneg (fun p _ => h0 p))
    _ ≤ _ := by rw [hone,Finset.sum_insert nb]; dsimp only [A]; linarith

end Erdos1052H2Two

end

/-! ## Component `FourFibers` -/

section

namespace Erdos1052Four
open Erdos1052Certificate Erdos1052SmoothTail Erdos1052H2Supply Erdos1052H2Supply.Support Erdos1052H2Two

theorem four_fiber_bound (S Q : Finset ℕ) (u k : ℕ → ℕ)
    (hs : ∀ p∈S,p.Prime) (hR : 3967∈S) (hmin : ∀ p∈S,3967≤p) (hc : S.card=4)
    (hcap : ∏ p∈S, (((p:ℚ)+1)/((p:ℚ)-2-(S.card:ℚ))) ≤ 2101/2097)
    (hpri : ∀ q∈Q,q.Prime ∧ 2223≤q ∧ q%3=1)
    (hk : ∀ q∈Q,1≤k q) (hval : ∀ q∈Q,q+1=2^(k q)*u q)
    (hsmooth : ∀ q∈Q,∀ s : ℕ,s.Prime → s∣u q → s∈S) :
    ∑ q∈Q,pathWeight q ≤ ((fiberCost 1+fiberCost 3967 : ℕ):ℚ)/scale + 402/10^7 := by
  classical
  let A : Finset ℕ := {1,3967}
  let T := Q.filter (fun q => u q∈A)
  let H := Q.filter (fun q => ¬ u q∈A)
  have lowF (x : ℕ) (hx : x∈A) :
      ∑ q∈T.filter (fun q => u q=x),pathWeight q ≤ (fiberCost x:ℚ)/scale := by
    have hx' : x=1 ∨ x=3967 ∨ x=19867 := by simp [A] at hx; tauto
    exact primary_full_fiber hx' _ k (fun q hq => by
      obtain ⟨h,e⟩ := Finset.mem_filter.mp hq
      rw [←e]; exact hval _ (Finset.mem_filter.mp h).1)
      (fun q hq => hpri q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
  have low := Finset.sum_le_sum lowF
  have maps (q : ℕ) (hq : q∈T) : u q∈A := (Finset.mem_filter.mp hq).2
  rw [Finset.sum_fiberwise_of_maps_to maps] at low
  have eval : (∑ x∈A,(fiberCost x:ℚ)/scale) = ((fiberCost 1+fiberCost 3967:ℕ):ℚ)/scale := by
    simp [A,add_div]
  rw [eval] at low
  let U := H.image u
  have pos (q : ℕ) (hq : q∈Q) : u q≠0 := by
    intro h; have hv := hval q hq; rw [h,mul_zero] at hv; omega
  have det (x : ℕ) (hx : x ∈ U) : x∉A ∧ x≠0 ∧ ∀ s : ℕ, s.Prime → s∣x → s∈S := by
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨h,hn⟩ := Finset.mem_filter.mp hq
    exact ⟨hn,pos q h,hsmooth q h⟩
  have uSum := other_oddparts S U hs hR hmin hc hcap (fun x h => (det x h).2)
    (fun h => (det 1 h).1 (by simp [A])) (fun h => (det 3967 h).1 (by simp [A]))
  have highF (x : ℕ) (hx : x∈U) :
      ∑ q∈H.filter (fun q => u q=x), pathWeight q ≤ (2001/1000:ℚ)*(1/(x:ℚ)) := by
    obtain ⟨ha,hx0,hm⟩ := det x hx
    have ne : x≠1 := fun he => ha (he ▸ (by simp [A]))
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hx0) (Nat.minFac_dvd x)
    have b := hmin _ (hm x.minFac (Nat.minFac_prime ne) (Nat.minFac_dvd x))
    exact (Finset.sum_le_sum (fun _ _ => min_le_right _ _)).trans
      (binary_smooth_fiber (u:=x) (by omega) _ k
        (fun q hq => hk q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
        (fun q hq => by
          obtain ⟨h,e⟩ := Finset.mem_filter.mp hq
          rw [←e]; exact hval _ (Finset.mem_filter.mp h).1))
  have high := Finset.sum_le_sum highF
  have mapsH (q : ℕ) (hq : q∈H) : u q∈U := Finset.mem_image_of_mem _ hq
  rw [Finset.sum_fiberwise_of_maps_to mapsH,←Finset.mul_sum] at high
  have comb := Finset.sum_filter_add_sum_filter_not Q (fun q => u q∈A) pathWeight
  change (∑ q∈T,pathWeight q) + (∑ q∈H,pathWeight q) = _ at comb
  rw [←comb]
  linarith only [low,high,uSum]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1200000 in
theorem primary_values : fiberCost 1 = 194563 ∧ fiberCost 3967 = 150465 := by decide +kernel

theorem not_four {n : ℕ} {S : Finset ℕ} (perf : ByUnitaryProduct n)
    (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (G : SimpleGraphInputs n S) (hR : 3967∈S) (hmin : ∀ p∈S,3967≤p)
    (hcap : ∏ p∈S, (((p:ℚ)+1)/((p:ℚ)-2-(S.card:ℚ))) ≤ 2101/2097)
    (hb : 32 ≤ padicValNat 2 n) (hc : S.card=4) : False := by
  let Q := roots n \ special
  have dat := fun q (hq : q∈Q) => generic_root_data G hq
  have bill := four_fiber_bound S Q rootOddPart rootIndex (fun p h => ((hS p).mp h).1)
    hR hmin hc hcap (fun q h => ⟨(dat q h).1,(dat q h).2.1,(dat q h).2.2.1⟩)
    (fun q h => (dat q h).2.2.2.1) (fun q h => (dat q h).2.2.2.2.2.1)
    (fun q h => (dat q h).2.2.2.2.2.2)
  have g := generic_forest_budget G pathWeight (fun r h l hl =>
    pathWeight_bound r l (Nat.prime_of_mem_primeFactors (mem_simple (mem_vertex (roots_subset n h))).1).one_lt hl)
  have low := mass_needed perf hS G.seven_mem hmin hc.le hb
  have high := g.trans (add_le_add bill special_path_bound)
  rw [primary_values.1,primary_values.2] at high
  norm_num [scale] at high low
  linarith only [high,low]

end Erdos1052Four

end

/-! ## Component `Erdos1052_TwoSeed` -/

section

namespace Erdos1052TwoSeed

open Erdos1052Certificate Erdos1052SmoothTail

/-- A further divisor test needed only for the seed endpoint candidate. -/
def seedTerm (z j : ℕ) : ℕ :=
  let k := 2*j+2
  if (2^k*z-1)%53=0 then 0 else rootTerm z k

def smallBill (z : ℕ) : ℕ :=
  (∑ j ∈ Finset.range 4, seedTerm z j) + up (3*scale) (256*z)

private def candidates : List ℕ := [7841,7937,8513,8609,9281,9377,9473,9857,10337,10433,10529,11393,11489,11681,11777,11969,12161,12641,13121,13217,13313,13697,14081,14177,14369,14561,14657,14753,15137,15233,15329,15809]

private def sieveWitness : List ℕ := [1,1,29,11,5,53,19,1,1,5,13,7,17,61,5,1,1,1,7,5,43,1,37,13,5,7,1,1,1,5,71,29,7,101,5,23,11,1,1,5,1,1,31,1,5,1,7,11,59,5,1,47,41,7,5,1,1,1,11,5,7,1,13,17,5,1,1,7,1,5,1,1,1,31,5,13,1,1,1,5,11,7,19,1,5]

private theorem candidate_complete (i : Fin 85) :
    let z := 96*(i.val+81)+65
    z.Prime → z ∈ candidates := by
  have checked : ∀ j : Fin 85, let n := 96*(j.val+81)+65
                               let d := sieveWitness.getD j.val 1
                               n ∈ candidates ∨ (1<d ∧ d<n ∧ n%d=0) := by
    intro ⟨j,hj⟩
    dsimp only
    interval_cases j <;> decide +kernel
  dsimp only
  intro hp
  rcases checked i with h|⟨h1,hl,hd⟩
  · exact h
  · rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hd) with h|h <;> omega

set_option maxRecDepth 8192 in
private theorem cost_7841 : smallBill 7841 ≤ 42000 := by decide +kernel

set_option maxRecDepth 8192 in
private theorem cost_7937 : smallBill 7937 ≤ 42000 := by decide +kernel

set_option maxRecDepth 8192 in
private theorem cost_8513 : smallBill 8513 ≤ 42000 := by decide +kernel

set_option maxRecDepth 8192 in
private theorem cost_8609 : smallBill 8609 ≤ 42000 := by decide +kernel

set_option maxRecDepth 8192 in
private theorem cost_9281 : smallBill 9281 ≤ 42000 := by decide +kernel

set_option maxRecDepth 8192 in
private theorem cost_9377 : smallBill 9377 ≤ 42000 := by decide +kernel

set_option maxRecDepth 8192 in
private theorem cost_9473 : smallBill 9473 ≤ 42000 := by decide +kernel

set_option maxRecDepth 8192 in
private theorem cost_9857 : smallBill 9857 ≤ 42000 := by decide +kernel

set_option maxRecDepth 8192 in
private theorem cost_10337 : smallBill 10337 ≤ 42000 := by decide +kernel

set_option maxRecDepth 8192 in
private theorem cost_10433 : smallBill 10433 ≤ 42000 := by decide +kernel

set_option maxRecDepth 8192 in
private theorem cost_10529 : smallBill 10529 ≤ 42000 := by decide +kernel

set_option maxRecDepth 8192 in
private theorem cost_11393 : smallBill 11393 ≤ 42000 := by decide +kernel

set_option maxRecDepth 8192 in
private theorem cost_11489 : smallBill 11489 ≤ 42000 := by decide +kernel

set_option maxRecDepth 8192 in
private theorem cost_11681 : smallBill 11681 ≤ 42000 := by decide +kernel

set_option maxRecDepth 8192 in
private theorem cost_11777 : smallBill 11777 ≤ 42000 := by decide +kernel

set_option maxRecDepth 8192 in
private theorem cost_11969 : smallBill 11969 ≤ 42000 := by decide +kernel

set_option maxRecDepth 8192 in
private theorem cost_12161 : smallBill 12161 ≤ 42000 := by decide +kernel

set_option maxRecDepth 8192 in
private theorem cost_12641 : smallBill 12641 ≤ 42000 := by decide +kernel

set_option maxRecDepth 8192 in
private theorem cost_13121 : smallBill 13121 ≤ 42000 := by decide +kernel

set_option maxRecDepth 8192 in
private theorem cost_13217 : smallBill 13217 ≤ 42000 := by decide +kernel

set_option maxRecDepth 8192 in
private theorem cost_13313 : smallBill 13313 ≤ 42000 := by decide +kernel

set_option maxRecDepth 8192 in
private theorem cost_13697 : smallBill 13697 ≤ 42000 := by decide +kernel

set_option maxRecDepth 8192 in
private theorem cost_14081 : smallBill 14081 ≤ 42000 := by decide +kernel

set_option maxRecDepth 8192 in
private theorem cost_14177 : smallBill 14177 ≤ 42000 := by decide +kernel

set_option maxRecDepth 8192 in
private theorem cost_14369 : smallBill 14369 ≤ 42000 := by decide +kernel

set_option maxRecDepth 8192 in
private theorem cost_14561 : smallBill 14561 ≤ 42000 := by decide +kernel

set_option maxRecDepth 8192 in
private theorem cost_14657 : smallBill 14657 ≤ 42000 := by decide +kernel

set_option maxRecDepth 8192 in
private theorem cost_14753 : smallBill 14753 ≤ 42000 := by decide +kernel

set_option maxRecDepth 8192 in
private theorem cost_15137 : smallBill 15137 ≤ 42000 := by decide +kernel

set_option maxRecDepth 8192 in
private theorem cost_15233 : smallBill 15233 ≤ 42000 := by decide +kernel

set_option maxRecDepth 8192 in
private theorem cost_15329 : smallBill 15329 ≤ 42000 := by decide +kernel

set_option maxRecDepth 8192 in
private theorem cost_15809 : smallBill 15809 ≤ 42000 := by decide +kernel

theorem finite_seed_certificate :
    ∀ i : Fin 85, let z := 96*(i.val+81)+65
                  z.Prime → smallBill z ≤ 42000 := by
  intro i
  dsimp only
  intro hp
  have h := candidate_complete i hp
  let z := 96*(i.val+81)+65
  change z ∈ candidates at h
  change smallBill z ≤ 42000
  generalize z = v at h ⊢
  simp only [candidates, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  exacts [cost_7841,cost_7937,cost_8513,cost_8609,cost_9281,cost_9377,cost_9473,cost_9857,cost_10337,cost_10433,cost_10529,cost_11393,cost_11489,cost_11681,cost_11777,cost_11969,cost_12161,cost_12641,cost_13121,cost_13217,cost_13313,cost_13697,cost_14081,cost_14177,cost_14369,cost_14561,cost_14657,cost_14753,cost_15137,cost_15233,cost_15329,cost_15809]

private theorem seed_exclude_of_odd_cofactor {q a b t : ℕ}
    (hp : q.Prime) (hq : 2 < q) (hfac : q - 1 = b * t)
    (ht : Odd t) (hb : b ∣ a) : ¬ q ∣ 2 ^ a + 1 := by
  let : Fact q.Prime := ⟨hp⟩
  let : Fact (2 < q) := ⟨hq⟩
  have h2 : (2 : ZMod q) ≠ 0 := by
    intro hz
    have hdiv : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using hz)
    exact (not_le_of_gt hq) (Nat.le_of_dvd (by decide) hdiv)
  obtain ⟨c, rfl⟩ := hb
  intro hd
  have h := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at h
  have hneg : (2 : ZMod q) ^ (b * c) = -1 := eq_neg_of_add_eq_zero_left h
  have he : (b * c) * t = (q - 1) * c := by rw [hfac]; ac_rfl
  apply ZMod.neg_one_ne_one (n := q)
  calc
    (-1 : ZMod q) = (-1 : ZMod q) ^ t := ht.neg_one_pow.symm
    _ = ((2 : ZMod q) ^ (b * c)) ^ t := by rw [hneg]
    _ = ((2 : ZMod q) ^ (q - 1)) ^ c := by rw [← pow_mul, he, pow_mul]
    _ = 1 := by rw [ZMod.pow_card_sub_one_eq_one h2, one_pow]

private theorem seed_prime_one_mod_32 {q a : ℕ}
    (hp : q.Prime) (hq : 2 < q) (ha : 16 ∣ a) (hseed : q ∣ 2 ^ a + 1) :
    32 ∣ q - 1 := by
  by_contra h32
  have exclude (b t : ℕ) (hf : q - 1 = b * t)
      (ht : Odd t) (hb : b ∣ a) : False :=
    seed_exclude_of_odd_cofactor hp hq hf ht hb hseed
  by_cases h16 : 16 ∣ q - 1
  · exact exclude 16 ((q - 1) / 16) (by omega) (Nat.odd_iff.mpr (by omega)) (by omega)
  by_cases h8 : 8 ∣ q - 1
  · exact exclude 8 ((q - 1) / 8) (by omega) (Nat.odd_iff.mpr (by omega)) (by omega)
  by_cases h4 : 4 ∣ q - 1
  · exact exclude 4 ((q - 1) / 4) (by omega) (Nat.odd_iff.mpr (by omega)) (by omega)
  by_cases h2 : 2 ∣ q - 1
  · exact exclude 2 ((q - 1) / 2) (by omega) (Nat.odd_iff.mpr (by omega)) (by omega)
  exact exclude 1 (q - 1) (by simp) (Nat.odd_iff.mpr (by omega)) (one_dvd a)

theorem seed_exponent_tail (u : ℕ) (hu : 1 ≤ u) (Q : Finset ℕ) (k : ℕ → ℕ)
    (hk : ∀ q ∈ Q, 9 ≤ k q) (hval : ∀ q ∈ Q, q+1=2^(k q)*u) :
    ∑ q ∈ Q, 2/((q:ℚ)-1) ≤ 3/(2^8*(u:ℚ)) := by
  have hg := index_geometric_sum 2 9 (by decide) Q k (fiber_indices_injective 2 u Q k hval) hk
  norm_num at hg
  have huq : (0:ℚ)<u := by exact_mod_cast hu
  have hcap (q : ℕ) (hq : q∈Q) : 2/((q:ℚ)-1) ≤ (3/(u:ℚ)) * (1/2:ℚ)^(k q) := by
    have hs : 3 ≤ k q := (by decide : 3≤9).trans (hk q hq)
    have hp := Nat.pow_le_pow_right (by decide : 0 < 2) hs
    have hl := Nat.mul_le_mul hp hu
    have ql : 8 ≤ q+1 := (hval q hq) ▸ hl
    have hq' : (7:ℚ) ≤ q := by exact_mod_cast (show 7≤q by omega)
    have he : (q:ℚ)+1 = (2:ℚ)^(k q)*(u:ℚ) := by exact_mod_cast hval q hq
    have hr : (3/(u:ℚ)) * (1/2:ℚ)^(k q) = 3/((q:ℚ)+1) := by
      rw [he, one_div_pow]
      simp [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
    rw [hr, div_le_div_iff₀ (by linarith) (by linarith)]
    linarith
  have ht := Finset.sum_le_sum hcap
  rw [← Finset.mul_sum] at ht
  calc
    _ ≤ _ := ht
    _ ≤ (3/(u:ℚ)) * (1/256) := mul_le_mul_of_nonneg_left hg (by positivity)
    _ = _ := by norm_num; ring

theorem large_seed_fiber {z : ℕ} (hz : 16000 ≤ z) (Q : Finset ℕ) (k : ℕ → ℕ)
    (hpos : ∀ q ∈ Q, 1 ≤ k q) (heven : ∀ q ∈ Q, Even (k q))
    (hval : ∀ q ∈ Q, q+1=2^(k q)*z) :
    ∑ q ∈ Q, 2/((q:ℚ)-1) ≤ 2/(3*(16000-1)) := by
  let j (q : ℕ) := k q/2
  have hk (q : ℕ) (hq : q ∈ Q) : 1 ≤ j q := by
    obtain ⟨m,hm⟩ := heven q hq
    dsimp [j]
    have := hpos q hq
    omega
  have hv (q : ℕ) (hq : q ∈ Q) : q+1 = 4^(j q)*z := by
    rw [hval q hq]
    obtain ⟨m,hm⟩ := heven q hq
    have ee : k q = 2*j q := by dsimp [j]; omega
    rw [ee, pow_mul]
    rfl
  have hm := index_geometric_sum 4 1 (by decide) Q j (fiber_indices_injective 4 z Q j hv) hk
  norm_num at hm
  have hzq : (16000:ℚ) ≤ z := by exact_mod_cast hz
  have hweight : 0 ≤ 2/((z:ℚ)-1) := by apply div_nonneg <;> linarith
  have hcap (q : ℕ) (hq : q∈Q) : 2/((q:ℚ)-1) ≤ (2/((z:ℚ)-1)) * (1/4:ℚ)^(j q) := by
    have hh := Nat.pow_le_pow_right (by decide : 0 < 4) (hk q hq)
    have hp : (4:ℚ) ≤ (4:ℚ)^(j q) := by exact_mod_cast hh
    have eq : (q:ℚ)+1 = (4:ℚ)^(j q)*(z:ℚ) := by exact_mod_cast hv q hq
    have dz : 0 < (z:ℚ)-1 := by linarith
    have d : (4:ℚ)^(j q)*((z:ℚ)-1) ≤ (q:ℚ)-1 := by nlinarith only [eq,hp]
    have d0 : 0 < (4:ℚ)^(j q)*((z:ℚ)-1) := mul_pos (by positivity) dz
    calc
      _ ≤ 2/((4:ℚ)^(j q)*((z:ℚ)-1)) := div_le_div_of_nonneg_left (by norm_num) d0 d
      _ = _ := by rw [one_div_pow]; simp [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
  have ht := Finset.sum_le_sum hcap
  rw [← Finset.mul_sum] at ht
  have hle : 2/((z:ℚ)-1) ≤ 2/(16000-1) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  calc
    _ ≤ _ := ht
    _ ≤ (2/((z:ℚ)-1))*(1/3) := mul_le_mul_of_nonneg_left hm hweight
    _ ≤ (2/(16000-1))*(1/3) := mul_le_mul_of_nonneg_right hle (by norm_num)
    _ = _ := by norm_num

private theorem small_even_fiber (z : ℕ) (Q : Finset ℕ) (k : ℕ → ℕ)
    (hpri : ∀ q ∈ Q, q.Prime ∧ 2223 ≤ q)
    (hke : ∀ q ∈ Q, k q % 2=0) (hk : ∀ q ∈ Q, 1≤k q ∧ k q ≤ 8)
    (hval : ∀ q ∈ Q, q+1=2^(k q)*z) :
    ∑ q ∈ Q, pathWeight q ≤ ((∑ j ∈ Finset.range 4, seedTerm z j : ℕ):ℚ)/scale := by
  classical
  let f := fun q => (k q-2)/2
  have he (q : ℕ) (hq : q∈Q) : 2*f q+2=k q := by
    dsimp [f]
    have h := hk q hq
    have h' := hke q hq
    omega
  have hi : Set.InjOn f ↑Q := by
    intro q hq p hp hh
    have h1 := he q hq
    rw [hh, he p hp] at h1
    have hv := hval q hq
    rw [←h1, ←hval p hp] at hv
    omega
  have hs : Q.image f ⊆ Finset.range 4 := by
    intro j hj
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hj
    apply Finset.mem_range.mpr
    have := hk q hq
    have := he q hq
    omega
  have point (q : ℕ) (hq : q∈Q) :
      pathWeight q ≤ ((seedTerm z (f q) : ℕ):ℚ)/scale := by
    have hv : 2^(k q)*z-1=q := by have := hval q hq; omega
    have h := hpri q hq
    have hm : q%53 ≠ 0 := by
      intro e
      rcases (Nat.dvd_prime h.1).mp (Nat.dvd_of_mod_eq_zero e) with h1|h1 <;> omega
    simp [pathWeight,seedTerm,rootTerm,he q hq,hv,hm,h.2,possible_of_large_prime h.1 h.2]
  have hs1 := Finset.sum_le_sum point
  rw [← Finset.sum_div] at hs1
  have hmono : (∑ q ∈ Q, seedTerm z (f q)) ≤ ∑ j ∈ Finset.range 4, seedTerm z j := by
    rw [← Finset.sum_image (f:=fun j => seedTerm z j) hi]
    exact Finset.sum_le_sum_of_subset hs
  exact hs1.trans (div_le_div_of_nonneg_right (by exact_mod_cast hmono) scale_pos.le)

private theorem round_up (n d : ℕ) (hd : 0 < d) : (n:ℚ)/d ≤ (up n d : ℕ) := by
  have hm := Nat.div_add_mod (n+d-1) d
  have ht := Nat.mod_lt (n+d-1) hd
  have hn : n ≤ up n d * d := by
    unfold up
    rw [Nat.mul_comm]
    omega
  apply (div_le_iff₀ (by exact_mod_cast hd)).mpr
  exact_mod_cast hn

/-- Uniform cost of all endpoints with odd part z in the two-repeater case. -/
theorem seed_mass_bound {z a : ℕ} (hz : 7756≤z) (hzp : z.Prime) (hzm : z%3=2)
    (ha : 16 ∣ a) (hseed : z ∣ 2^a+1)
    (Q : Finset ℕ) (k : ℕ → ℕ)
    (hp : ∀ q ∈ Q, q.Prime ∧ 2223≤q ∧ q%3=1)
    (hk : ∀ q ∈ Q, 1≤k q) (hval : ∀ q ∈ Q, q+1=2^(k q)*z) :
    ∑ q ∈ Q, pathWeight q ≤ (42:ℚ)/10^6 := by
  classical
  have hpar (q : ℕ) (hq : q∈Q) : k q % 2=0 :=
    (exp_parity (hval q hq) (hp q hq).2.2).2 hzm
  have hw (T : Finset ℕ) : ∑ q ∈ T, pathWeight q ≤ ∑ q ∈ T, 2/((q:ℚ)-1) :=
    Finset.sum_le_sum fun _ _ => min_le_right _ _
  by_cases hlarge : 16000≤z
  · exact ((hw Q).trans (large_seed_fiber hlarge Q k hk
      (fun q hq => even_iff_two_dvd.mpr (Nat.dvd_of_mod_eq_zero (hpar q hq))) hval)).trans (by norm_num)
  have h32 := seed_prime_one_mod_32 hzp (by omega) ha hseed
  let i : Fin 85 := ⟨z/96-81, by omega⟩
  have hi : 96*(i.val+81)+65=z := by dsimp [i]; omega
  have hb := finite_seed_certificate i
  dsimp only at hb
  rw [hi] at hb
  have hbill := hb hzp
  let L := Q.filter (fun q => k q≤8)
  let H := Q.filter (fun q => ¬k q≤8)
  have low := small_even_fiber z L k (fun q hq => ⟨(hp q (Finset.mem_filter.mp hq).1).1,
    (hp q (Finset.mem_filter.mp hq).1).2.1⟩) (fun q hq => hpar q (Finset.mem_filter.mp hq).1)
    (fun q hq => ⟨hk q (Finset.mem_filter.mp hq).1,(Finset.mem_filter.mp hq).2⟩)
    (fun q hq => hval q (Finset.mem_filter.mp hq).1)
  have high := (hw H).trans (seed_exponent_tail z (by omega) H k
    (fun q hq => by have := (Finset.mem_filter.mp hq).2; omega)
    (fun q hq => hval q (Finset.mem_filter.mp hq).1))
  have hround : (3:ℚ)/(2^8*(z:ℚ)) ≤ (up (3*scale) (256*z):ℚ)/scale := by
    apply (le_div_iff₀ scale_pos).mpr
    have h := round_up (3*scale) (256*z) (by positivity)
    push_cast at h
    rw [show (2:ℚ)^8 = 256 by norm_num, div_mul_eq_mul_div]
    exact h
  have hbq : ((smallBill z:ℕ):ℚ)/scale ≤ (42:ℚ)/10^6 := by
    apply (div_le_iff₀ scale_pos).mpr
    norm_num [scale]
    exact_mod_cast hbill
  have sp := Finset.sum_filter_add_sum_filter_not Q (fun q => k q≤8) pathWeight
  change (∑ q ∈ L, pathWeight q) + ∑ q ∈ H, pathWeight q = _ at sp
  rw [←sp]
  apply le_trans _ hbq
  unfold smallBill
  rw [Nat.cast_add,add_div]
  exact add_le_add low (high.trans hround)

end Erdos1052TwoSeed

end

/-! ## Component `Erdos1052_Two_Fibers` -/

section

/-! The higher-degree and ordinary root fibers for S={3967,z}. -/
namespace Erdos1052Two
open Erdos1052SmoothTail Erdos1052Certificate

theorem two_smooth_degree {z : ℕ} (hz : 7756 ≤ z) (hzp : z.Prime)
    (U : Finset ℕ)
    (hu : ∀ u ∈ U, u ≠ 0 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ ({3967,z} : Finset ℕ))
    (hn1 : 1 ∉ U) (hnR : 3967 ∉ U) (hnz : z ∉ U) :
    ∑ u ∈ U, 1 / (u : ℚ) ≤
      (3967/3966 : ℚ) * (7756/7755) -
        1 - 1/3967 - 1/7756 := by
  classical
  let S : Finset ℕ := {3967,z}
  let J : Finset ℕ := insert 1 (insert 3967 (insert z U))
  have zR : z ≠ 3967 := by omega
  have z1 : z ≠ 1 := by omega
  have hpR : Nat.Prime 3967 := by norm_num
  have hp : ∀ r ∈ S, r.Prime := by
    simp only [S, Finset.mem_insert, Finset.mem_singleton]
    rintro r (rfl|rfl)
    exacts [hpR, hzp]
  have hsimple (t : ℕ) (ht : t ∈ S) :
      t ≠ 0 ∧ ∀ r : ℕ, r.Prime → r ∣ t → r ∈ S :=
    ⟨(hp t ht).ne_zero, fun r hr hd => ((Nat.prime_dvd_prime_iff_eq hr (hp t ht)).mp hd) ▸ ht⟩
  have hf : ∀ u ∈ J, u ≠ 0 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ S := by
    intro u hm
    simp only [J, Finset.mem_insert] at hm
    rcases hm with rfl | rfl | rfl | hm
    · exact ⟨by decide, fun r hr hd => (hr.ne_one (Nat.dvd_one.mp hd)).elim⟩
    · exact hsimple _ (by simp [S])
    · exact hsimple _ (by simp [S])
    · exact hu _ hm
  have hbase := smooth_recip S hp J hf
  have hRz : 3967 ∉ insert z U := by simp [Ne.symm zR, hnR]
  have h1z : 1 ∉ insert 3967 (insert z U) := by simp [Ne.symm z1, hn1]
  dsimp only [J] at hbase
  rw [Finset.sum_insert h1z, Finset.sum_insert hRz, Finset.sum_insert hnz] at hbase
  simp only [S, Finset.prod_insert (show 3967 ∉ ({z} : Finset ℕ) by simp [Ne.symm zR]),
    Finset.prod_singleton, Nat.cast_ofNat, Nat.cast_one, div_one] at hbase
  let A : ℚ := 3967/3966
  have hA : 0 ≤ A-1 := by norm_num [A]
  have zq : (7756 : ℚ) ≤ z := by exact_mod_cast hz
  have z0 : (0:ℚ) < z := by linarith
  have zsub : 0 < (z:ℚ)-1 := by linarith
  have ident (x : ℚ) (hx : 1 < x) :
      A * (x / (x-1)) - 1/x = A + (A-1)/(x-1) + 1/(x*(x-1)) := by
    have h1 : x-1 ≠ 0 := by linarith
    have h0 : x ≠ 0 := by linarith
    field_simp
    ring
  have hmono : A * ((z:ℚ)/((z:ℚ)-1)) - 1/(z:ℚ) ≤
      A * (7756/7755) - 1/7756 := by
    rw [ident z (by linarith)]
    have h2 : (A-1) / ((z:ℚ)-1) ≤ (A-1) / 7755 :=
      div_le_div_of_nonneg_left hA (by norm_num) (by linarith)
    have hxy : (7756:ℚ)*7755 ≤ (z:ℚ)*((z:ℚ)-1) :=
      mul_le_mul zq (by linarith) (by norm_num) z0.le
    have h3 : 1 / ((z:ℚ)*((z:ℚ)-1)) ≤ 1/(7756*7755) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hxy
    calc
      _ ≤ A + (A-1)/7755 + 1/(7756*7755) := by linarith only [h2,h3]
      _ = _ := by norm_num [A]
  norm_num [A] at hmono hbase ⊢
  linarith only [hbase,hmono]

private theorem exponent_sum_discount (Q : Finset ℕ) (k : ℕ → ℕ) {u : ℕ}
    (hinj : Set.InjOn k ↑Q) (hpos : ∀ q ∈ Q, 1 ≤ k q)
    (hpri : ∀ q ∈ Q, q%3=1) (hv : ∀ q ∈ Q, q+1=2^(k q)*u) :
    ∑ q ∈ Q, (1/2 : ℚ)^(k q) ≤ 3/4 := by
  let J := Q.image k
  have h0 : 0 ∉ J := by
    rintro hh
    obtain ⟨q,hq,eq⟩ := Finset.mem_image.mp hh
    have := hpos q hq
    omega
  have missing : 1 ∉ J ∨ 2 ∉ J := by
    by_cases h1 : 1 ∈ J
    · right
      intro h2
      obtain ⟨a,ha,hh1⟩ := Finset.mem_image.mp h1
      obtain ⟨b,hb,hh2⟩ := Finset.mem_image.mp h2
      have x := hv a ha
      have y := hv b hb
      rw [hh1] at x
      rw [hh2] at y
      norm_num at x y
      have := hpri a ha
      have := hpri b hb
      omega
    · exact Or.inl h1
  have he : ∑ j ∈ J, (1/2 : ℚ)^j = ∑ q ∈ Q, (1/2 : ℚ)^(k q) := Finset.sum_image hinj
  rw [←he]
  rcases missing with h | h
  · have hg := geom_inv_le (z:=2) (by decide) (insert 1 (insert 0 J))
    rw [Finset.sum_insert (by simp [h]),Finset.sum_insert h0] at hg
    norm_num at hg
    linarith only [hg]
  · have hg := geom_inv_le (z:=2) (by decide) (insert 2 (insert 0 J))
    rw [Finset.sum_insert (by simp [h]),Finset.sum_insert h0] at hg
    norm_num at hg
    linarith only [hg]

private theorem binary_discount_fiber {u : ℕ} (hu : 2100 ≤ u) (Q : Finset ℕ)
    (k : ℕ → ℕ) (hpos : ∀ q ∈ Q, 1 ≤ k q)
    (hpri : ∀ q ∈ Q, q%3=1) (hval : ∀ q ∈ Q, q + 1 = 2^(k q)*u) :
    ∑ q ∈ Q, 2/((q:ℚ)-1) ≤ (2001/1000*(3/4):ℚ) * (1/(u:ℚ)) := by
  have huq : (2100:ℚ) ≤ u := by exact_mod_cast hu
  have hu0 : 0 < (u:ℚ) := by linarith
  have hinj : Set.InjOn k ↑Q := by
    intro x hx y hy h
    have h1 := hval x hx
    have h2 := hval y hy
    rw [h] at h1
    omega
  have hmass (q : ℕ) (hq : q ∈ Q) : 2/((q:ℚ)-1) ≤
      (2001/1000:ℚ) * (1/(u:ℚ)) * (1/2:ℚ)^(k q) := by
    have hp : (2:ℕ) ≤ 2^(k q) := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (hpos q hq)
    have hbig := Nat.mul_le_mul hp hu
    have hpow : (q:ℚ)+1 = (2:ℚ)^(k q)*(u:ℚ) := by exact_mod_cast hval q hq
    have hlen : 4200 ≤ q+1 := (hval q hq) ▸ hbig
    have hq0 : (4199:ℚ) ≤ q := by exact_mod_cast (show 4199 ≤ q by omega)
    have hden : 0 < (q:ℚ)-1 := by linarith
    have he : (2001/1000:ℚ) * (1/(u:ℚ)) * (1/2:ℚ)^(k q)
        = (2001/1000:ℚ)/((q:ℚ)+1) := by
      rw [hpow, one_div_pow]
      ring
    rw [he, div_le_div_iff₀ hden (by linarith)]
    linarith
  have his := Finset.sum_le_sum hmass
  rw [← Finset.mul_sum] at his
  have hweight : 0 ≤ (2001/1000:ℚ)*(1/(u:ℚ)) := by positivity
  have hwhole := mul_le_mul_of_nonneg_left (exponent_sum_discount Q k hinj hpos hpri hval) hweight
  exact (his.trans hwhole).trans_eq (by ring)

theorem two_high_root_tail {z : ℕ} (hz : 7756 ≤ z) (hzp : z.Prime)
    (Q : Finset ℕ) (u k : ℕ → ℕ)
    (hpri : ∀ q ∈ Q, q%3=1) (hpos : ∀ q ∈ Q, 1 ≤ k q) (hval : ∀ q ∈ Q, q+1=2^(k q)*u q)
    (hhigh : ∀ q ∈ Q, 2100 ≤ u q ∧ u q ≠ 3967 ∧ u q ≠ z)
    (hsmooth : ∀ q ∈ Q, ∀ s : ℕ, s.Prime → s ∣ u q → s ∈ ({3967,z} : Finset ℕ)) :
    ∑ q ∈ Q, 2/((q:ℚ)-1) ≤ (170/10^9 : ℚ) := by
  classical
  let U := Q.image u
  have hi (x : ℕ) (hx : x∈U) : 2100 ≤ x ∧ x ≠ 3967 ∧ x ≠ z := by
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hx
    exact hhigh q hq
  have hS := two_smooth_degree hz hzp U (fun x hx => by
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hx
    exact ⟨by have := (hhigh q hq).1; omega,hsmooth q hq⟩)
    (fun h => by have := (hi _ h).1; omega)
    (fun h => (hi _ h).2.1 rfl) (fun h => (hi _ h).2.2 rfl)
  have hf (x : ℕ) (hx : x ∈ U) :
      ∑ q ∈ Q.filter (fun q => u q = x), 2/((q:ℚ)-1) ≤ (2001/1000*(3/4):ℚ)*(1/(x:ℚ)) :=
    binary_discount_fiber (hi _ hx).1 _ k
      (fun q hq => hpos q (Finset.mem_filter.mp hq).1)
      (fun q hq => hpri q (Finset.mem_filter.mp hq).1)
      (fun q hq => by
        obtain ⟨h,e⟩ := Finset.mem_filter.mp hq
        rw [←e]
        exact hval q h)
  have ht := Finset.sum_le_sum hf
  rw [← Finset.mul_sum] at ht
  rw [← Finset.sum_fiberwise_of_maps_to (g := u) (t := U) (fun q hq => Finset.mem_image_of_mem _ hq)]
  exact (ht.trans (mul_le_mul_of_nonneg_left hS (by norm_num))).trans (by norm_num)

theorem all_fiber_bound {z : ℕ} {seedCost : ℚ} (hz : 7756 ≤ z) (hzp : z.Prime)
    (Q : Finset ℕ) (u k : ℕ → ℕ)
    (hpri : ∀ q ∈ Q, q.Prime ∧ 2223≤q ∧ q%3=1)
    (hk : ∀ q ∈ Q, 1≤k q) (hval : ∀ q ∈ Q, q+1=2^(k q)*u q)
    (hseed : ∀ F : Finset ℕ, (∀ q ∈ F, q.Prime ∧ 2223 ≤ q ∧ q%3=1) →
      (∀ q ∈ F, 1≤k q) → (∀ q ∈ F, q+1=2^(k q)*z) →
      ∑ q ∈ F, pathWeight q ≤ seedCost)
    (hsmooth : ∀ q ∈ Q, ∀ s : ℕ, s.Prime → s ∣ u q → s ∈ ({3967,z} : Finset ℕ)) :
    ∑ q ∈ Q, pathWeight q ≤
      ((fiberCost 1 + fiberCost 3967 : ℕ) : ℚ)/scale +
        seedCost + (170/10^9:ℚ) := by
  classical
  let A : Finset ℕ := {1,3967,z}
  let T := Q.filter (fun q => u q ∈ A)
  let H := Q.filter (fun q => ¬ u q ∈ A)
  let cost (s : ℕ) : ℚ := if s=z then seedCost else (fiberCost s:ℚ)/scale
  have bounded (x : ℕ) (hx : x∈A) :
      ∑ q ∈ T.filter (fun q => u q=x), pathWeight q ≤ cost x := by
    let F := T.filter (fun q => u q=x)
    have hm (q : ℕ) (hq : q∈F) : q∈Q :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
    have hv (q : ℕ) (hq : q∈F) : q+1=2^(k q)*x := by
      rw [hval q (hm q hq),(Finset.mem_filter.mp hq).2]
    by_cases e : x=z
    · subst x
      have h := hseed F (fun q hq => hpri q (hm q hq)) (fun q hq => hk q (hm q hq)) hv
      simpa [cost] using h
    · have hcase : x=1 ∨ x=3967 := by
        simpa [A, e] using hx
      have h := primary_full_fiber (hcase.imp_right Or.inl) F k hv (fun q hq => hpri q (hm q hq))
      simpa [cost,e] using h
  have low := Finset.sum_le_sum bounded
  have maps (q : ℕ) (hq : q∈T) : u q∈A := (Finset.mem_filter.mp hq).2
  rw [Finset.sum_fiberwise_of_maps_to maps] at low
  have sumcost : ∑ x ∈ A, cost x =
      ((fiberCost 1 + fiberCost 3967 : ℕ) : ℚ)/scale + seedCost := by
    have h1 : 1 ≠ z := by omega
    have hR : 3967 ≠ z := by omega
    simp [A, cost, h1, hR, add_div]
    ring
  rw [sumcost] at low
  have hH (q : ℕ) (hq : q∈H) : 2100≤u q ∧ u q≠3967 ∧ u q≠z := by
    obtain ⟨hq,hn⟩ := Finset.mem_filter.mp hq
    have ex : u q ≠ 1 ∧ u q ≠ 3967 ∧ u q ≠ z := by
      simpa only [A,Finset.mem_insert,Finset.mem_singleton,not_or] using hn
    have hv : u q ≠ 0 := by
      intro e
      have := hval q hq
      rw [e,mul_zero] at this
      omega
    have hmf := hsmooth q hq (u q).minFac (Nat.minFac_prime ex.1) (Nat.minFac_dvd _)
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hv) (Nat.minFac_dvd (u q))
    simp only [Finset.mem_insert,Finset.mem_singleton] at hmf
    exact ⟨by omega, ex.2⟩
  have high : ∑ q ∈ H, pathWeight q ≤ (170/10^9:ℚ) :=
    (Finset.sum_le_sum (fun q (_ : q ∈ H) => min_le_right ((cap 3 q:ℚ)/scale) (2/((q:ℚ)-1)))).trans (two_high_root_tail hz hzp H u k
      (fun q hq => (hpri q (Finset.mem_filter.mp hq).1).2.2)
      (fun q hq => hk q (Finset.mem_filter.mp hq).1)
      (fun q hq => hval q (Finset.mem_filter.mp hq).1) hH
      (fun q hq => hsmooth q (Finset.mem_filter.mp hq).1))
  have hsplit := Finset.sum_filter_add_sum_filter_not Q (fun q => u q∈A) pathWeight
  change (∑ q ∈ T, pathWeight q) + ∑ q ∈ H, pathWeight q = _ at hsplit
  rw [←hsplit]
  exact add_le_add low high

end Erdos1052Two

end

/-! ## Component `Erdos1052_H2_TwoStructure` -/

section

/-! The simple-prime forest and the residual mass when exactly two odd primes
occur with exponent at least two. The finite path arguments below use the
graph definitions and cap certificates of the 19867 exclusion. -/

namespace Erdos1052H2Two

open Erdos1052H2Supply Erdos1052H2Supply.Support Erdos1052Certificate Erdos1052PathBudget

set_option maxRecDepth 12000 in
structure TwoInputs (n : ℕ) (S : Finset ℕ) : Prop extends SimpleGraphInputs n S where
  binary : 48 ≤ padicValNat 2 n
  sixteen : 16 ∣ padicValNat 2 n
  support : ∃ z, S = {z,3967} ∧ z.Prime ∧ z % 3 = 2 ∧ 7756 ≤ z ∧ z ∣ 2^padicValNat 2 n+1
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem two_inputs_of_h2 {n : ℕ} {S : Finset ℕ}
    (perf : ByUnitaryProduct n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hadm : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hcap : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n)
    (h31 : 31 ∣ n) (h223 : 223 ∣ n) (h607 : 607 ∣ n)
    (hN : ∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z))
    (h16 : 16 ∣ padicValNat 2 n) (h64 : padicValNat 2 n % 64 ≠ 32)
    (hx : 3967 ∈ S)
    (hgap : ∀ z ∈ S, z ≠ 3967 → 7756 ≤ z ∧
      (3 ≤ S.card → 15292 ≤ z) ∧ (4 ≤ S.card → 50003 ≤ z))
    (h31source : ∀ q ∈ n.primeFactors, q ≠ 3967 → ¬ 31 ∣ 1 + q ^ n.factorization q)
    (h20 : 20 ≤ padicValNat 2 n) (hcard : S.card = 2) : TwoInputs n S := by

  obtain ⟨z,hz,hzd,hmod⟩ := (hN S subset_rfl
    (fun p hp => ⟨((hS p).mp hp).1,hadm p hp⟩) hcap).1
  have hne : z ≠ 3967 := fun h => (by decide : ¬ 3967 % 3 = 2) (h ▸ hmod)
  have high := (hgap z hz hne).1
  have zp := ((hS z).mp hz).1
  have pair : ({z,3967} : Finset ℕ) ⊆ S :=
    Finset.insert_subset hz (Finset.singleton_subset_iff.mpr hx)
  have hc : ({z,3967} : Finset ℕ).card = 2 := by simp [hne]
  have eqS := (Finset.eq_of_subset_of_card_le pair (by rw [hcard,hc])).symm
  have gg := fun q hq he => (hgap q hq he).1
  exact ⟨simple_graph_inputs_of_h2 perf hS h3 h5 h7 h19 h31 h223 h607 hx gg h31source,
    by clear * - h16 h20 h64; omega, h16, ⟨z,eqS,zp,hmod,high,hzd⟩⟩

set_option maxRecDepth 12000 in
theorem two_root_data {n p : ℕ} {S : Finset ℕ} (I : TwoInputs n S)
    (hp : p ∈ roots n \ special) :
    p.Prime ∧ 2223 ≤ p ∧ p%3=1 ∧ 1 ≤ rootIndex p ∧ Odd (rootOddPart p) ∧
      p+1 = 2^(rootIndex p)*rootOddPart p ∧
      ∀ q, q.Prime → q ∣ rootOddPart p → q ∈ S :=
  generic_root_data I.toSimpleGraphInputs hp

set_option maxRecDepth 12000 in
theorem two_forest_budget {n : ℕ} {S : Finset ℕ} (I : TwoInputs n S) (cap : ℕ → ℚ)
    (hcap : ∀ r ∈ roots n, ∀ rest : List ℕ, (r :: rest).IsChain AdmissibleEdge →
      mass (r :: rest) ≤ cap r) :
    ∑ p ∈ simple n \ seven, (1:ℚ)/p ≤
      (∑ r ∈ roots n \ special, cap r) +
        ∑ r ∈ special, (cap r-(1:ℚ)/r) :=
  generic_forest_budget I.toSimpleGraphInputs cap hcap

set_option maxRecDepth 12000 in
theorem two_required_simple_mass {n z : ℕ} {S : Finset ℕ}
    (perf : ByUnitaryProduct n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hsupp : S = {z,3967}) (hz : 7756 ≤ z)
    (h2 : 48 ≤ padicValNat 2 n) (hs : seven ⊆ simple n) :
    (1887/4196191:ℚ) ≤ (∑ p ∈ simple n \ seven, 1/(p:ℚ)) +
      (1/3967^2 + 1/(z:ℚ)^2 + 1/2^48) := by
  have h := generic_required_mass perf hS hs
  rw [hsupp,Finset.sum_insert (by simpa only [Finset.mem_singleton] using (by omega : z ≠ 3967)),
    Finset.sum_singleton] at h
  have ha : (1:ℚ)/2^(padicValNat 2 n) ≤ (1:ℚ)/2^48 :=
    one_div_le_one_div_of_le (by norm_num) (pow_le_pow_right₀ (by norm_num) h2)
  norm_num at h ha ⊢
  linarith

end Erdos1052H2Two

end

/-! ## Component `TwoConclusion` -/

section

/-! Every candidate in the two-repeater branch of #55857 is impossible. -/
namespace Erdos1052H2Two
open Erdos1052H2Supply Erdos1052H2Supply.Support Erdos1052Certificate

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1200000 in
private theorem cost_values : fiberCost 1 = 194563 ∧ fiberCost 3967 = 150465 := by decide +kernel

theorem not_two {n : ℕ} {S : Finset ℕ} (perf : ByUnitaryProduct n)
    (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (I : TwoInputs n S) : False := by
  obtain ⟨z,hs,zp,zm,hz,seed⟩ := I.support
  let Q := roots n \ special
  have dat := fun q (hq : q∈Q) => two_root_data I hq
  have bill := Erdos1052Two.all_fiber_bound hz zp Q rootOddPart rootIndex
    (fun q h => ⟨(dat q h).1,(dat q h).2.1,(dat q h).2.2.1⟩)
    (fun q h => (dat q h).2.2.2.1) (fun q h => (dat q h).2.2.2.2.2.1)
    (fun F => Erdos1052TwoSeed.seed_mass_bound hz zp zm I.sixteen seed F rootIndex)
    (fun q h s hp hd => by have v := (dat q h).2.2.2.2.2.2 s hp hd; simpa [hs,Finset.mem_insert,or_comm] using v)
  have gb := two_forest_budget I pathWeight (fun r hr l hl =>
    pathWeight_bound r l (Nat.prime_of_mem_primeFactors (mem_simple (mem_vertex (roots_subset n hr))).1).one_lt hl)
  have both := gb.trans (add_le_add bill special_path_bound)
  have t := two_required_simple_mass perf hS hs hz I.binary I.seven_mem
  rw [cost_values.1,cost_values.2] at both
  have hzq : (7756:ℚ) ≤ z := by exact_mod_cast hz
  have hi : (1:ℚ)/(z:ℚ)^2 ≤ 1/7756^2 :=
    one_div_le_one_div_of_le (by norm_num) (pow_le_pow_left₀ (by norm_num) hzq _)
  norm_num [scale] at both t hi
  linarith only [both,t,hi]

end Erdos1052H2Two

end

/-! ## Component `Erdos1052_Triple_Fibers` -/

section

/-! Paired 2-mod-3 fibers for a support of three repeated odd primes. -/
namespace Erdos1052Triple
open Erdos1052SmoothTail Erdos1052Certificate

theorem degree {z w : ℕ} (hz : 15292 ≤ z) (hw : 15292 ≤ w) (hzw : z ≠ w)
    (hzp : z.Prime) (hwp : w.Prime)
    (U : Finset ℕ)
    (hu : ∀ u ∈ U, u ≠ 0 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ ({3967,w,z} : Finset ℕ))
    (hn1 : 1 ∉ U) (hnR : 3967 ∉ U) (hnP : w ∉ U) (hnz : z ∉ U) :
    ∑ u ∈ U, 1 / (u : ℚ) ≤
      (3967/3966 : ℚ) * (15292/15291) * (15292/15291) -
        1 - 1/3967 - 1/15292 - 1/15292 := by
  classical
  let S : Finset ℕ := {3967,w,z}
  let J : Finset ℕ := insert 1 (insert 3967 (insert w (insert z U)))
  have zR : z ≠ 3967 := by omega
  have zP : z ≠ w := hzw
  have z1 : z ≠ 1 := by omega
  have hpR : Nat.Prime 3967 := by norm_num
  have hpP : Nat.Prime w := hwp
  have wR : w ≠ 3967 := by omega
  have w1 : w ≠ 1 := by omega
  have hp : ∀ r ∈ S, r.Prime := by
    simp only [S, Finset.mem_insert, Finset.mem_singleton]
    rintro r (rfl|rfl|rfl)
    exacts [hpR, hpP, hzp]
  have hsimple (t : ℕ) (ht : t ∈ S) :
      t ≠ 0 ∧ ∀ r : ℕ, r.Prime → r ∣ t → r ∈ S :=
    ⟨(hp t ht).ne_zero, fun r hr hd => ((Nat.prime_dvd_prime_iff_eq hr (hp t ht)).mp hd) ▸ ht⟩
  have hf : ∀ u ∈ J, u ≠ 0 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ S := by
    intro u hm
    simp only [J, Finset.mem_insert] at hm
    rcases hm with rfl | rfl | rfl | rfl | hm
    · exact ⟨by decide, fun r hr hd => (hr.ne_one (Nat.dvd_one.mp hd)).elim⟩
    · exact hsimple _ (by simp [S])
    · exact hsimple _ (by simp [S])
    · exact hsimple _ (by simp [S])
    · exact hu _ hm
  have hbase := smooth_recip S hp J hf
  have hRz : 3967 ∉ insert w (insert z U) := by simp [Ne.symm zR, Ne.symm wR, hnR]
  have hPz : w ∉ insert z U := by simp [Ne.symm zP, hnP]
  have h1z : 1 ∉ insert 3967 (insert w (insert z U)) := by simp [Ne.symm z1, Ne.symm w1, hn1]
  dsimp only [J] at hbase
  rw [Finset.sum_insert h1z, Finset.sum_insert hRz, Finset.sum_insert hPz, Finset.sum_insert hnz] at hbase
  simp only [S, Finset.prod_insert (show 3967 ∉ ({w,z} : Finset ℕ) by simp [Ne.symm zR,Ne.symm wR]),
    Finset.prod_insert (show w ∉ ({z} : Finset ℕ) by simp [Ne.symm zP]),
    Finset.prod_singleton, Nat.cast_ofNat, Nat.cast_one, div_one] at hbase
  have hzq : (15292:ℚ) ≤ z := by exact_mod_cast hz
  have hwq : (15292:ℚ) ≤ w := by exact_mod_cast hw
  let A : ℚ := 3967 / 3966
  have hA : 1 ≤ A := by norm_num [A]
  have step (x : ℚ) (hx : (15292:ℚ) ≤ x) (B : ℚ) (hB : 1 ≤ B) :
      B*(x/(x-1)) - 1/x ≤ B*(15292/15291) - 1/15292 := by
    have hx0 : 0 < x := by linarith
    have xd : 0 < x-1 := by linarith
    have h2 : (B-1)/(x-1) ≤ (B-1)/15291 :=
      div_le_div_of_nonneg_left (by linarith) (by norm_num) (by linarith)
    have hxy : (15292:ℚ)*15291 ≤ x*(x-1) := mul_le_mul hx (by linarith) (by norm_num) hx0.le
    have h3 : (1:ℚ)/(x*(x-1)) ≤ 1/(15292*15291) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hxy
    calc
      _ = B + (B-1)/(x-1) + 1/(x*(x-1)) := by field_simp; ring
      _ ≤ B + (B-1)/15291 + 1/(15292*15291) := by linarith only [h2,h3]
      _ = _ := by ring
  have h1w : 1 ≤ (w:ℚ)/((w:ℚ)-1) := (one_le_div (by linarith)).mpr (by linarith)
  have zz := step z hzq (A*((w:ℚ)/((w:ℚ)-1))) (one_le_mul_of_one_le_of_one_le hA h1w)
  have ww := step w hwq (A*(15292/15291)) (one_le_mul_of_one_le_of_one_le hA (by norm_num))
  dsimp only [A] at zz ww
  norm_num at hbase zz ww ⊢
  linarith only [hbase,zz,ww]

theorem linear_even {z : ℕ} (hz : 2 ≤ z) (Q : Finset ℕ) (k : ℕ → ℕ)
    (hpos : ∀ q ∈ Q, 1 ≤ k q) (heven : ∀ q ∈ Q, Even (k q))
    (hval : ∀ q ∈ Q, q+1=2^(k q)*z) :
    ∑ q ∈ Q, 2/((q:ℚ)-1) ≤ 2/(3*((z:ℚ)-1)) := by
  let j (q : ℕ) := k q/2
  have hk (q : ℕ) (hq : q ∈ Q) : 1 ≤ j q := by
    obtain ⟨m,hm⟩ := heven q hq
    dsimp [j]
    have := hpos q hq
    omega
  have hv (q : ℕ) (hq : q ∈ Q) : q+1 = 4^(j q)*z := by
    rw [hval q hq]
    obtain ⟨m,hm⟩ := heven q hq
    have ee : k q = 2*j q := by dsimp [j]; omega
    rw [ee, pow_mul]
    rfl
  have hm := index_geometric_sum 4 1 (by decide) Q j (fiber_indices_injective 4 z Q j hv) hk
  norm_num at hm
  have hzq : (2:ℚ) ≤ z := by exact_mod_cast hz
  have hweight : 0 ≤ 2/((z:ℚ)-1) := by apply div_nonneg <;> linarith
  have hcap (q : ℕ) (hq : q∈Q) : 2/((q:ℚ)-1) ≤ (2/((z:ℚ)-1)) * (1/4:ℚ)^(j q) := by
    have hh := Nat.pow_le_pow_right (by decide : 0 < 4) (hk q hq)
    have hp : (4:ℚ) ≤ (4:ℚ)^(j q) := by exact_mod_cast hh
    have eq : (q:ℚ)+1 = (4:ℚ)^(j q)*(z:ℚ) := by exact_mod_cast hv q hq
    have dz : 0 < (z:ℚ)-1 := by linarith
    have d : (4:ℚ)^(j q)*((z:ℚ)-1) ≤ (q:ℚ)-1 := by nlinarith only [eq,hp]
    have d0 : 0 < (4:ℚ)^(j q)*((z:ℚ)-1) := mul_pos (by positivity) dz
    calc
      _ ≤ 2/((4:ℚ)^(j q)*((z:ℚ)-1)) := div_le_div_of_nonneg_left (by norm_num) d0 d
      _ = _ := by rw [one_div_pow]; simp [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
  have ht := Finset.sum_le_sum hcap
  rw [← Finset.mul_sum] at ht
  exact (ht.trans (mul_le_mul_of_nonneg_left hm hweight)).trans_eq (by simp [div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc])

theorem high {z w : ℕ} (hz : 15292 ≤ z) (hw : 15292 ≤ w) (hzw : z ≠ w) (hzp : z.Prime) (hwp : w.Prime)
    (Q : Finset ℕ) (u k : ℕ → ℕ)
    (hpos : ∀ q ∈ Q, 1 ≤ k q) (hval : ∀ q ∈ Q, q+1=2^(k q)*u q)
    (hhigh : ∀ q ∈ Q, 2100 ≤ u q ∧ u q ≠ 3967 ∧ u q ≠ w ∧ u q ≠ z)
    (hsmooth : ∀ q ∈ Q, ∀ s : ℕ, s.Prime → s ∣ u q → s ∈ ({3967,w,z} : Finset ℕ)) :
    ∑ q ∈ Q, 2/((q:ℚ)-1) ≤ (219/10^9 : ℚ) := by
  classical
  let U := Q.image u
  have hi (x : ℕ) (hx : x∈U) : 2100 ≤ x ∧ x ≠ 3967 ∧ x ≠ w ∧ x ≠ z := by
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hx
    exact hhigh q hq
  have hS := degree hz hw hzw hzp hwp U (fun x hx => by
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hx
    exact ⟨by have := (hhigh q hq).1; omega,hsmooth q hq⟩)
    (fun h => by have := (hi _ h).1; omega)
    (fun h => (hi _ h).2.1 rfl) (fun h => (hi _ h).2.2.1 rfl) (fun h => (hi _ h).2.2.2 rfl)
  have hf (x : ℕ) (hx : x ∈ U) :
      ∑ q ∈ Q.filter (fun q => u q = x), 2/((q:ℚ)-1) ≤ (2001/1000:ℚ)*(1/(x:ℚ)) :=
    binary_smooth_fiber (hi _ hx).1 _ k
      (fun q hq => hpos q (Finset.mem_filter.mp hq).1)
      (fun q hq => by
        obtain ⟨h,e⟩ := Finset.mem_filter.mp hq
        rw [←e]
        exact hval q h)
  have ht := Finset.sum_le_sum hf
  rw [← Finset.mul_sum] at ht
  rw [← Finset.sum_fiberwise_of_maps_to (g := u) (t := U) (fun q hq => Finset.mem_image_of_mem _ hq)]
  exact (ht.trans (mul_le_mul_of_nonneg_left hS (by norm_num))).trans (by norm_num)

theorem all_triple {z w : ℕ} (hz : 15292 ≤ z) (hw : 15292 ≤ w) (hzw : z ≠ w)
    (hzp : z.Prime) (hwp : w.Prime) (hmodz : z%3=2) (hmodw : w%3=2)
    (Q : Finset ℕ) (u k : ℕ → ℕ)
    (hpri : ∀ q ∈ Q, q.Prime ∧ 2223≤q ∧ q%3=1)
    (hk : ∀ q ∈ Q, 1≤k q) (hval : ∀ q ∈ Q, q+1=2^(k q)*u q)
    (hsmooth : ∀ q ∈ Q, ∀ s : ℕ, s.Prime → s ∣ u q → s ∈ ({3967,w,z} : Finset ℕ)) :
    ∑ q ∈ Q, pathWeight q ≤
      ((fiberCost 1 + fiberCost 3967 : ℕ) : ℚ)/scale +
        2/(3*((w:ℚ)-1)) + 2/(3*((z:ℚ)-1)) + (219/10^9:ℚ) := by
  classical
  let A : Finset ℕ := {1,3967,w,z}
  let T := Q.filter (fun q => u q ∈ A)
  let H := Q.filter (fun q => ¬ u q ∈ A)
  let cost (s : ℕ) : ℚ := if s=z then 2/(3*((z:ℚ)-1)) else if s=w then 2/(3*((w:ℚ)-1)) else (fiberCost s:ℚ)/scale
  have bounded (x : ℕ) (hx : x∈A) :
      ∑ q ∈ T.filter (fun q => u q=x), pathWeight q ≤ cost x := by
    let F := T.filter (fun q => u q=x)
    have hm (q : ℕ) (hq : q∈F) : q∈Q :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
    have hv (q : ℕ) (hq : q∈F) : q+1=2^(k q)*x := by
      rw [hval q (hm q hq),(Finset.mem_filter.mp hq).2]
    by_cases e : x=z
    · subst x
      have h := (Finset.sum_le_sum (fun q (_ : q∈F) => min_le_right ((cap 3 q:ℚ)/scale) (2/((q:ℚ)-1)))).trans (linear_even (by omega : 2≤z) F k (fun q hq => hk q (hm q hq))
        (fun q hq => even_iff_two_dvd.mpr (Nat.dvd_of_mod_eq_zero
          ((exp_parity (hv q hq) (hpri q (hm q hq)).2.2).2 hmodz))) hv)
      simpa [cost,F,pathWeight] using h
    · by_cases ew : x=w
      · subst x
        have h := (Finset.sum_le_sum (fun q (_ : q∈F) => min_le_right ((cap 3 q:ℚ)/scale) (2/((q:ℚ)-1)))).trans (linear_even (by omega : 2≤w) F k (fun q hq => hk q (hm q hq))
          (fun q hq => even_iff_two_dvd.mpr (Nat.dvd_of_mod_eq_zero
            ((exp_parity (hv q hq) (hpri q (hm q hq)).2.2).2 hmodw))) hv)
        simpa [cost,e,F,pathWeight] using h
      · have hcase : x=1 ∨ x=3967 := by simpa [A,e,ew] using hx
        have h := primary_full_fiber (hcase.imp_right Or.inl) F k hv (fun q hq => hpri q (hm q hq))
        simpa [cost,e,ew] using h
  have low := Finset.sum_le_sum bounded
  have maps (q : ℕ) (hq : q∈T) : u q∈A := (Finset.mem_filter.mp hq).2
  rw [Finset.sum_fiberwise_of_maps_to maps] at low
  have sumcost : ∑ x ∈ A, cost x =
      ((fiberCost 1 + fiberCost 3967 : ℕ) : ℚ)/scale + 2/(3*((w:ℚ)-1)) + 2/(3*((z:ℚ)-1)) := by
    have h1 : 1 ≠ z := by omega
    have hR : 3967 ≠ z := by omega
    have hP : w ≠ z := Ne.symm hzw
    have h1w : 1 ≠ w := by omega
    have hrw : 3967 ≠ w := by omega
    simp [A, cost, h1, hR, hP, h1w, hrw, add_div]
    ring
  rw [sumcost] at low
  have hH (q : ℕ) (hq : q∈H) : 2100≤u q ∧ u q≠3967 ∧ u q≠w ∧ u q≠z := by
    obtain ⟨hq,hn⟩ := Finset.mem_filter.mp hq
    have ex : u q ≠ 1 ∧ u q ≠ 3967 ∧ u q ≠ w ∧ u q ≠ z := by
      simpa only [A,Finset.mem_insert,Finset.mem_singleton,not_or] using hn
    have hv : u q ≠ 0 := by
      intro e
      have := hval q hq
      rw [e,mul_zero] at this
      omega
    have hmf := hsmooth q hq (u q).minFac (Nat.minFac_prime ex.1) (Nat.minFac_dvd _)
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hv) (Nat.minFac_dvd (u q))
    simp only [Finset.mem_insert,Finset.mem_singleton] at hmf
    exact ⟨by omega, ex.2⟩
  have high : ∑ q ∈ H, pathWeight q ≤ (219/10^9:ℚ) :=
    (Finset.sum_le_sum (fun q (_ : q∈H) => min_le_right ((cap 3 q:ℚ)/scale) (2/((q:ℚ)-1)))).trans (high hz hw hzw hzp hwp H u k
      (fun q hq => hk q (Finset.mem_filter.mp hq).1)
      (fun q hq => hval q (Finset.mem_filter.mp hq).1) hH
      (fun q hq => hsmooth q (Finset.mem_filter.mp hq).1))
  have hsplit := Finset.sum_filter_add_sum_filter_not Q (fun q => u q∈A) pathWeight
  change (∑ q ∈ T, pathWeight q) + ∑ q ∈ H, pathWeight q = _ at hsplit
  rw [←hsplit]
  exact add_le_add low high

end Erdos1052Triple

end

/-! ## Component `Erdos1052_Triple` -/

section

/-! The three-repeater case with both additional primes congruent to 2 modulo 3. -/
namespace Erdos1052Triple
open Erdos1052H2Supply Erdos1052H2Supply.Support Erdos1052Certificate Erdos1052H2Two

theorem paired_weights {z w : ℕ} (hz : 15292 ≤ z) (hw : 15292 ≤ w) (hzw : z ≠ w)
    {S : Finset ℕ} (he : S = {3967,w,z})
    (hcap : ∏ p ∈ S, (((p:ℚ)+1)/((p:ℚ)-2-(S.card:ℚ))) ≤ 2101/2097) :
    2/(3*((w:ℚ)-1))+2/(3*((z:ℚ)-1)) ≤ (1633:ℚ)/(9*4160448) := by
  have zr : 3967 ≠ z := by omega
  have wr : 3967 ≠ w := by omega
  have wz := Ne.symm hzw
  have hc : S.card=3 := by simp [he,wr,zr,wz]
  rw [hc,he,Finset.prod_insert (by simp [wr,zr]),Finset.prod_insert (by simp [wz]),
    Finset.prod_singleton] at hcap
  have zq : (15292:ℚ)≤z := by exact_mod_cast hz
  have wq : (15292:ℚ)≤w := by exact_mod_cast hw
  have id (p : ℚ) (hp : 15292≤p) : (p+1)/(p-2-3) = 1+6/(p-5) := by
    have h : p-5≠0 := by linarith
    rw [show p-2-3=p-5 by ring]
    field_simp; ring
  norm_num only [Nat.cast_ofNat] at hcap
  rw [id w wq,id z zq] at hcap
  norm_num at hcap
  have hn : 0 ≤ (6/((w:ℚ)-5))*(6/((z:ℚ)-5)) :=
    mul_nonneg (div_nonneg (by norm_num) (by linarith)) (div_nonneg (by norm_num) (by linarith))
  have joint : 6/((w:ℚ)-5)+6/((z:ℚ)-5) ≤ 1633/4160448 := by
    linarith only [hcap,hn]
  have step (p : ℚ) (hp : 15292≤p) : 2/(3*(p-1)) ≤ (1/9)*(6/(p-5)) := by
    have hlo : 1/(p-1) ≤ 1/(p-5) :=
      div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
    calc
      _ = (2/3)*(1/(p-1)) := by simp [div_eq_mul_inv,mul_left_comm,mul_comm,mul_assoc]
      _ ≤ (2/3)*(1/(p-5)) := mul_le_mul_of_nonneg_left hlo (by norm_num)
      _ = _ := by ring
  linarith only [step w wq,step z zq,joint]

private theorem fiber_values : fiberCost 1 = 194563 ∧ fiberCost 3967 = 150465 := by
  decide +kernel

theorem exclude_three_even_fibers {n z w : ℕ} {S : Finset ℕ}
    (perf : ByUnitaryProduct n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (I : SimpleGraphInputs n S) (hA : 22 ≤ padicValNat 2 n)
    (he : S = {3967,w,z}) (hw : 15292 ≤ w) (hz : 15292 ≤ z) (hzw : z≠w)
    (hmw : w%3=2) (hmz : z%3=2)
    (hcap : ∏ p ∈ S, (((p:ℚ)+1)/((p:ℚ)-2-(S.card:ℚ))) ≤ 2101/2097) : False := by
  have hwp := ((hS w).mp (he ▸ by simp)).1
  have hzp := ((hS z).mp (he ▸ by simp)).1
  have joint := paired_weights hz hw hzw he hcap
  have gb := generic_forest_budget I pathWeight (fun r hr l hl =>
    pathWeight_bound r l
      (Nat.prime_of_mem_primeFactors (mem_simple (mem_vertex (roots_subset n hr))).1).one_lt hl)
  let Q := roots n \ special
  have dat := fun q (hq : q ∈ Q) => generic_root_data I hq
  have bill := all_triple hz hw hzw hzp hwp hmz hmw Q rootOddPart rootIndex
    (fun q hq => ⟨(dat q hq).1,(dat q hq).2.1,(dat q hq).2.2.1⟩)
    (fun q hq => (dat q hq).2.2.2.1)
    (fun q hq => (dat q hq).2.2.2.2.2.1)
    (fun q hq s hs hd => he ▸ ((dat q hq).2.2.2.2.2.2 s hs hd))
  rw [fiber_values.1,fiber_values.2] at bill
  dsimp only [Q] at bill
  have upper := gb.trans (add_le_add bill special_path_bound)
  have low := generic_required_mass perf hS I.seven_mem
  have wr : 3967≠w := by omega
  have zr : 3967≠z := by omega
  have wz := Ne.symm hzw
  rw [he,Finset.sum_insert (by simp [wr,zr]),Finset.sum_insert (by simp [wz]),Finset.sum_singleton] at low
  have aa : (1:ℚ)/2^(padicValNat 2 n) ≤ (1:ℚ)/2^22 :=
    one_div_le_one_div_of_le (by norm_num) (pow_le_pow_right₀ (by norm_num) hA)
  have sq (b : ℕ) (hb : 15292≤b) : (1:ℚ)/(b:ℚ)^2 ≤ 1/15292^2 :=
    one_div_le_one_div_of_le (by norm_num) (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hb) 2)
  have sw := sq w hw
  have sz := sq z hz
  norm_num [scale] at joint low upper aa sw sz
  linarith only [joint,low,upper,aa,sw,sz]

end Erdos1052Triple

end

/-! ## Component `Erdos1052_Triple_Linear` -/

section

/-! Separate numerical budgets for the two variable linear root fibers. -/
namespace Erdos1052Triple
open Erdos1052SmoothTail Erdos1052Certificate

theorem shifted_without_first {w : ℕ} (hw : 2≤w) (Q : Finset ℕ) (k : ℕ → ℕ)
    (hk : ∀ q ∈ Q, 3≤k q)
    (hval : ∀ q ∈ Q, q+1=2^(k q)*w) :
    ∑ q ∈ Q, pathWeight q ≤ 1/(2*((w:ℚ)-1)) := by
  have wm : (2:ℚ) ≤ w := by exact_mod_cast hw
  have hg := index_geometric_sum 2 3 (by decide) Q k (fiber_indices_injective 2 w Q k hval) hk
  norm_num at hg
  have mass (q : ℕ) (hq : q∈Q) : 2/((q:ℚ)-1) ≤
      (2/((w:ℚ)-1)) * (1/2:ℚ)^(k q) := by
    have eq : (q:ℚ)+1 = (2:ℚ)^(k q)*(w:ℚ) := by exact_mod_cast hval q hq
    have pow' : (8:ℕ) ≤ 2^(k q) := Nat.pow_le_pow_right (by decide : 0<2) (hk q hq)
    have hh : (8:ℚ) ≤ (2:ℚ)^(k q) := by exact_mod_cast pow'
    have wp : 0 < (w:ℚ)-1 := by linarith
    have dd : (2:ℚ)^(k q)*((w:ℚ)-1) ≤ (q:ℚ)-1 := by nlinarith only [eq,hh]
    calc
      _ ≤ 2/((2:ℚ)^(k q)*((w:ℚ)-1)) :=
        div_le_div_of_nonneg_left (by norm_num) (mul_pos (by positivity) wp) dd
      _ = _ := by rw [one_div_pow]; simp [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
  have sum := Finset.sum_le_sum mass
  rw [← Finset.mul_sum] at sum
  have pos : 0 ≤ 2/((w:ℚ)-1) := div_nonneg (by norm_num) (by linarith)
  have hi := sum.trans (mul_le_mul_of_nonneg_left hg pos)
  have lo : ∑ q ∈ Q, pathWeight q ≤ ∑ q ∈ Q, 2/((q:ℚ)-1) :=
    Finset.sum_le_sum (fun _ _ => min_le_right _ _)
  have wn : (w:ℚ)-1 ≠ 0 := by linarith
  exact (lo.trans hi).trans_eq (by field_simp [wn] <;> ring)

theorem all_three_costs {z w : ℕ} (hz : 15292 ≤ z) (hw : 15292 ≤ w) (hzw : z ≠ w)
    (hzp : z.Prime) (hwp : w.Prime) {zc wc : ℚ}
    (Q : Finset ℕ) (u k : ℕ → ℕ)
    (hpri : ∀ q ∈ Q, q.Prime ∧ 2223≤q ∧ q%3=1)
    (hk : ∀ q ∈ Q, 1≤k q) (hval : ∀ q ∈ Q, q+1=2^(k q)*u q)
    (hbz : ∀ F : Finset ℕ, F ⊆ Q → (∀ q ∈ F, q+1=2^(k q)*z) → ∑ q ∈ F, pathWeight q ≤ zc)
    (hbw : ∀ F : Finset ℕ, F ⊆ Q → (∀ q ∈ F, q+1=2^(k q)*w) → ∑ q ∈ F, pathWeight q ≤ wc)
    (hsmooth : ∀ q ∈ Q, ∀ s : ℕ, s.Prime → s ∣ u q → s ∈ ({3967,w,z} : Finset ℕ)) :
    ∑ q ∈ Q, pathWeight q ≤
      ((fiberCost 1 + fiberCost 3967 : ℕ) : ℚ)/scale +
        wc + zc + (219/10^9:ℚ) := by
  classical
  let A : Finset ℕ := {1,3967,w,z}
  let T := Q.filter (fun q => u q ∈ A)
  let H := Q.filter (fun q => ¬ u q ∈ A)
  let cost (s : ℕ) : ℚ := if s=z then zc else if s=w then wc else (fiberCost s:ℚ)/scale
  have bounded (x : ℕ) (hx : x∈A) :
      ∑ q ∈ T.filter (fun q => u q=x), pathWeight q ≤ cost x := by
    let F := T.filter (fun q => u q=x)
    have hm (q : ℕ) (hq : q∈F) : q∈Q :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
    have hv (q : ℕ) (hq : q∈F) : q+1=2^(k q)*x := by
      rw [hval q (hm q hq),(Finset.mem_filter.mp hq).2]
    by_cases e : x=z
    · subst x
      have h := hbz F (fun _ hq => hm _ hq) hv
      simpa [cost] using h
    · by_cases ew : x=w
      · subst x
        have h := hbw F (fun _ hq => hm _ hq) hv
        simpa [cost,e] using h
      · have hcase : x=1 ∨ x=3967 := by simpa [A,e,ew] using hx
        have h := primary_full_fiber (hcase.imp_right Or.inl) F k hv (fun q hq => hpri q (hm q hq))
        simpa [cost,e,ew] using h
  have low := Finset.sum_le_sum bounded
  have maps (q : ℕ) (hq : q∈T) : u q∈A := (Finset.mem_filter.mp hq).2
  rw [Finset.sum_fiberwise_of_maps_to maps] at low
  have sumcost : ∑ x ∈ A, cost x =
      ((fiberCost 1 + fiberCost 3967 : ℕ) : ℚ)/scale + wc + zc := by
    have h1 : 1 ≠ z := by omega
    have hR : 3967 ≠ z := by omega
    have hP : w ≠ z := Ne.symm hzw
    have h1w : 1 ≠ w := by omega
    have hrw : 3967 ≠ w := by omega
    simp [A, cost, h1, hR, hP, h1w, hrw, add_div]
    ring
  rw [sumcost] at low
  have hH (q : ℕ) (hq : q∈H) : 2100≤u q ∧ u q≠3967 ∧ u q≠w ∧ u q≠z := by
    obtain ⟨hq,hn⟩ := Finset.mem_filter.mp hq
    have ex : u q ≠ 1 ∧ u q ≠ 3967 ∧ u q ≠ w ∧ u q ≠ z := by
      simpa only [A,Finset.mem_insert,Finset.mem_singleton,not_or] using hn
    have hv : u q ≠ 0 := by
      intro e
      have := hval q hq
      rw [e,mul_zero] at this
      omega
    have hmf := hsmooth q hq (u q).minFac (Nat.minFac_prime ex.1) (Nat.minFac_dvd _)
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hv) (Nat.minFac_dvd (u q))
    simp only [Finset.mem_insert,Finset.mem_singleton] at hmf
    exact ⟨by omega, ex.2⟩
  have high : ∑ q ∈ H, pathWeight q ≤ (219/10^9:ℚ) :=
    (Finset.sum_le_sum (fun q (_ : q∈H) => min_le_right ((cap 3 q:ℚ)/scale) (2/((q:ℚ)-1)))).trans (high hz hw hzw hzp hwp H u k
      (fun q hq => hk q (Finset.mem_filter.mp hq).1)
      (fun q hq => hval q (Finset.mem_filter.mp hq).1) hH
      (fun q hq => hsmooth q (Finset.mem_filter.mp hq).1))
  have hsplit := Finset.sum_filter_add_sum_filter_not Q (fun q => u q∈A) pathWeight
  change (∑ q ∈ T, pathWeight q) + ∑ q ∈ H, pathWeight q = _ at hsplit
  rw [←hsplit]
  exact add_le_add low high

end Erdos1052Triple

end

/-! ## Component `Erdos1052_Triple_Mixed` -/

section

/-! A mixed triple must have 2w−1 among the actual simple prime divisors. -/
namespace Erdos1052Triple
open Erdos1052H2Supply Erdos1052H2Supply.Support Erdos1052Certificate Erdos1052H2Two

theorem exclude_mixed_without_first {n z w : ℕ} {S : Finset ℕ}
    (perf : ByUnitaryProduct n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (I : SimpleGraphInputs n S) (hA : 22 ≤ padicValNat 2 n)
    (he : S = {3967,w,z}) (hw : 15292 ≤ w) (hz : 15292 ≤ z) (hzw : z≠w)
    (hmw : w%3=1) (hmz : z%3=2) (hnw : 2*w-1 ∉ simple n)
    (hcap : ∏ p ∈ S, (((p:ℚ)+1)/((p:ℚ)-2-(S.card:ℚ))) ≤ 2101/2097) : False := by
  have hwp := ((hS w).mp (he ▸ by simp)).1
  have hzp := ((hS z).mp (he ▸ by simp)).1
  have joint := paired_weights hz hw hzw he hcap
  have gb := generic_forest_budget I pathWeight (fun r hr l hl =>
    pathWeight_bound r l
      (Nat.prime_of_mem_primeFactors (mem_simple (mem_vertex (roots_subset n hr))).1).one_lt hl)
  let Q := roots n \ special
  have dat := fun q (hq : q ∈ Q) => generic_root_data I hq
  have bz (F : Finset ℕ) (sub : F ⊆ Q) (val : ∀ q ∈ F, q+1=2^(rootIndex q)*z) :
      ∑ q ∈ F, pathWeight q ≤ 2/(3*((z:ℚ)-1)) := by
    have lo : ∑ q ∈ F, pathWeight q ≤ ∑ q ∈ F, 2/((q:ℚ)-1) :=
      Finset.sum_le_sum (fun _ _ => min_le_right _ _)
    exact lo.trans (linear_even (by omega) F rootIndex (fun q hq => (dat q (sub hq)).2.2.2.1)
      (fun q hq => even_iff_two_dvd.mpr (Nat.dvd_of_mod_eq_zero
        ((exp_parity (val q hq) (dat q (sub hq)).2.2.1).2 hmz))) val)
  have bw (F : Finset ℕ) (sub : F ⊆ Q) (val : ∀ q ∈ F, q+1=2^(rootIndex q)*w) :
      ∑ q ∈ F, pathWeight q ≤ 2/(3*((w:ℚ)-1)) := by
    have bound := shifted_without_first (by omega : 2≤w) F rootIndex (fun q hq => by
      have hQ := sub hq
      have parity := (exp_parity (val q hq) (dat q hQ).2.2.1).1 hmw
      have small : rootIndex q ≠ 1 := by
        intro e
        have hv := val q hq
        rw [e,pow_one] at hv
        have rel : 2*w-1=q := by omega
        exact hnw (rel ▸ mem_vertex (roots_subset n (Finset.sdiff_subset hQ)))
      omega) val
    have wq : (15292:ℚ)≤w := by exact_mod_cast hw
    apply bound.trans
    apply (div_le_div_iff₀ (by linarith : 0<2*((w:ℚ)-1)) (by linarith : 0<3*((w:ℚ)-1))).mpr
    linarith
  have bill := all_three_costs hz hw hzw hzp hwp Q rootOddPart rootIndex
    (fun q hq => ⟨(dat q hq).1,(dat q hq).2.1,(dat q hq).2.2.1⟩)
    (fun q hq => (dat q hq).2.2.2.1)
    (fun q hq => (dat q hq).2.2.2.2.2.1) bz bw
    (fun q hq s hs hd => he ▸ ((dat q hq).2.2.2.2.2.2 s hs hd))
  have nums : fiberCost 1 = 194563 ∧ fiberCost 3967 = 150465 := by decide +kernel
  rw [nums.1,nums.2] at bill
  dsimp only [Q] at bill
  have upper := gb.trans (add_le_add bill special_path_bound)
  have low := generic_required_mass perf hS I.seven_mem
  have wr : 3967≠w := by omega
  have zr : 3967≠z := by omega
  have wz := Ne.symm hzw
  rw [he,Finset.sum_insert (by simp [wr,zr]),Finset.sum_insert (by simp [wz]),Finset.sum_singleton] at low
  have aa : (1:ℚ)/2^(padicValNat 2 n) ≤ (1:ℚ)/2^22 :=
    one_div_le_one_div_of_le (by norm_num) (pow_le_pow_right₀ (by norm_num) hA)
  have sq (b : ℕ) (hb : 15292≤b) : (1:ℚ)/(b:ℚ)^2 ≤ 1/15292^2 :=
    one_div_le_one_div_of_le (by norm_num) (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hb) 2)
  have sw := sq w hw
  have sz := sq z hz
  norm_num [scale] at joint low upper aa sw sz
  linarith only [joint,low,upper,aa,sw,sz]

end Erdos1052Triple

end

/-! ## Component `MixedSurvivor` -/

section

/-! Exact structure forced by the H2 assumptions of ogawa-tdu's PR #55857. -/
namespace Erdos1052H2Two
open Erdos1052H2Supply Erdos1052H2Supply.Support Erdos1052Four Erdos1052Triple

/-- Surviving ordered triple. The witness `z` is the Fermat seed and `w` is the
other repeated prime. The simple prime `2*w-1` supplies one copy of `w`. -/
def MixedSurvivor (n : ℕ) (S : Finset ℕ) : Prop :=
  S.card = 3 ∧ ¬ 19867 ∣ n ∧
    ∃ z w, S = {3967,w,z} ∧ z.Prime ∧ w.Prime ∧ 15292 ≤ z ∧ 15292 ≤ w ∧
      z ≠ w ∧ z%3=2 ∧ w%3=1 ∧ z ∣ 2^(padicValNat 2 n)+1 ∧
      Even (n.factorization z) ∧ 2*w-1 ∈ simple n

theorem triple_support {S : Finset ℕ} {z : ℕ} (hcard : S.card = 3)
    (hr : 3967 ∈ S) (hz : z ∈ S) (hmod : z%3=2)
    (hP : ∀ p ∈ S, p.Prime) (hgap : ∀ p∈S, p ≠ 3967 → 15292 ≤ p) :
    ∃ w, S = {3967,w,z} ∧ w.Prime ∧ z.Prime ∧ 15292 ≤ w ∧ 15292 ≤ z ∧ z ≠ w := by
  have zR : z ≠ 3967 := fun h => (by decide : ¬ 3967 % 3=2) (h ▸ hmod)
  let pair : Finset ℕ := {z,3967}
  have sub : pair ⊆ S := Finset.insert_subset hz (Finset.singleton_subset_iff.mpr hr)
  have count : pair.card = 2 := by simp [pair,zR]
  have ex : (S \ pair).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_sdiff_of_subset sub,hcard,count]
    decide
  obtain ⟨w,hw⟩ := ex
  obtain ⟨ws,nmem⟩ := Finset.mem_sdiff.mp hw
  have wz : w ≠ z := fun h => nmem (h ▸ Finset.mem_insert_self _ _)
  have wR : w ≠ 3967 := fun h => nmem (by simp [pair,h])
  have ss : ({3967,w,z} : Finset ℕ) ⊆ S :=
    Finset.insert_subset hr (Finset.insert_subset ws (Finset.singleton_subset_iff.mpr hz))
  have count3 : ({3967,w,z} : Finset ℕ).card = 3 := by simp [wz,Ne.symm wR,Ne.symm zR]
  exact ⟨w, (Finset.eq_of_subset_of_card_le ss (by rw [hcard,count3])).symm,
    hP _ ws,hP _ hz,hgap _ ws wR,hgap _ hz zR,wz.symm⟩


set_option maxHeartbeats 1400000 in
theorem mixed_survivor {n : ℕ} {S : Finset ℕ}
    (perf : ByUnitaryProduct n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hadm : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hcap : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n)
    (h31 : 31 ∣ n) (h223 : 223 ∣ n) (h607 : 607 ∣ n)
    (hN : ∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z))
    (h16 : 16 ∣ padicValNat 2 n) (h64 : padicValNat 2 n % 64 ≠ 32)
    (hsmall : ∀ q : ℕ, q.Prime → q ∣ n → q < 152 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31)
    (h991 : ¬ 991 ∣ n) (hx : 3967 ∈ S)
    (hlo : 2 ≤ S.card) (hhi : S.card ≤ 4)
    (hgap : ∀ z ∈ S, z ≠ 3967 → 7756 ≤ z ∧
      (3 ≤ S.card → 15292 ≤ z) ∧ (4 ≤ S.card → 50003 ≤ z))
    (h31source : ∀ q ∈ n.primeFactors, q ≠ 3967 → ¬ 31 ∣ 1 + q ^ n.factorization q) : MixedSurvivor n S := by
  have gap := fun p hp he => (hgap p hp he).1
  have hs := seven_mem perf.2.ne' hS gap h3 h5 h7 h19 h31 h223 h607
  have graph := simple_graph_of_h2 perf hS hs hx gap h31source
  have ha := binary_at_least_48 perf hs h16 h64
  have hne2 (hc2 : S.card = 2) : False :=
    not_two perf hS (two_inputs_of_h2 perf hS hadm hcap h3 h5 h7 h19 h31 h223 h607
      hN h16 h64 hx hgap h31source ((by decide : 20 ≤ 48).trans ha) hc2)
  have hmin (p : ℕ) (hp : p ∈ S) : 3967 ≤ p := by
    by_cases he : p = 3967
    · exact he.ge
    · exact (by decide : 3967≤7756).trans (gap _ hp he)
  have hne4 (hc4 : S.card = 4) : False :=
    not_four perf hS graph hx hmin hcap ((by decide : 32 ≤ 48).trans ha) hc4
  have middle (k : ℕ) (lo : 2 ≤ k) (hi : k ≤ 4) (h₂ : k ≠ 2) (h₄ : k ≠ 4) : k = 3 := by omega
  have hc3 := middle _ hlo hhi hne2 hne4
  obtain ⟨⟨z,hz,hzd,hzm⟩,heven⟩ := hN S subset_rfl
    (fun p hp => ⟨((hS p).mp hp).1,hadm p hp⟩) hcap
  obtain ⟨w,he,wp,zp,wl,zl,hzw⟩ := triple_support hc3 hx hz hzm
    (fun p hp => ((hS p).mp hp).1)
    (fun p hp h => (hgap p hp h).2.1 hc3.ge)
  have h22 := (by decide : 22 ≤ 48).trans ha
  have wm2 : w%3 ≠ 2 := fun hm =>
    exclude_three_even_fibers perf hS graph h22 he wl zl hzw hm hzm hcap
  have wm0 : w%3 ≠ 0 := by
    intro h
    have e := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) wp).mp
      (Nat.dvd_of_mod_eq_zero h)
    clear * - wl e
    omega
  have wm : w%3 = 1 := by clear * - wm2 wm0; omega
  have hfirst : 2*w-1 ∈ simple n := by
    by_contra hn
    exact exclude_mixed_without_first perf hS graph h22 he wl zl hzw wm hzm hn hcap
  have h19867 := not_dvd_19867_of_h2 perf hS hadm hcap h3 h5 h7 h19 h31 h223 h607
    hN h16 h64 hsmall h991 hx hgap h31source
  exact ⟨hc3,h19867,z,w,he,zp,wp,zl,wl,hzw,hzm,wm,hzd,heven z hz hzm,hfirst⟩

end Erdos1052H2Two

end

/-! ## Component `LinearOdd` -/

section

/-! All odd powers in the fiber q+1=2^k w cost at most 4/(3(w-1)). -/
namespace Erdos1052H2Mixed
open Erdos1052Certificate Erdos1052SmoothTail

theorem linear_odd {w : ℕ} (hw : 2 ≤ w) (F : Finset ℕ) (k : ℕ → ℕ)
    (hodd : ∀ q∈F,k q%2=1) (hval : ∀ q∈F, q+1=2^(k q)*w) :
    ∑ q∈F,pathWeight q ≤ 4/(3*((w:ℚ)-1)) := by
  let j := fun q => k q / 2
  have val (q : ℕ) (hq : q∈F) : q+1=4^(j q)*(2*w) := by
    have ex : k q = 2*(j q)+1 := by dsimp [j]; have := hodd q hq; omega
    rw [hval q hq,ex,pow_succ,pow_mul]
    norm_num
    ring
  have geom := index_geometric_sum 4 0 (by decide) F j
    (fiber_indices_injective 4 (2*w) F j val) (fun _ _ => Nat.zero_le _)
  have wq : (2:ℚ)≤w := by exact_mod_cast hw
  have den : 0 < (w:ℚ)-1 := by linarith
  have point (q : ℕ) (hq : q∈F) :
      pathWeight q ≤ (1/((w:ℚ)-1)) * (1/4:ℚ)^(j q) := by
    have eq : (q:ℚ)+1 = (4:ℚ)^(j q)*(2*(w:ℚ)) := by exact_mod_cast val q hq
    have hp : (1:ℚ)≤4^(j q) := one_le_pow₀ (by norm_num)
    have a : (4:ℚ)^(j q)*(2*((w:ℚ)-1)) ≤ (q:ℚ)-1 := by linarith only [eq,hp]
    have a0 : 0 < (4:ℚ)^(j q)*(2*((w:ℚ)-1)) := mul_pos (by positivity) (by linarith)
    calc
      _ ≤ 2/((q:ℚ)-1) := min_le_right _ _
      _ ≤ 2/((4:ℚ)^(j q)*(2*((w:ℚ)-1))) := div_le_div_of_nonneg_left (by norm_num) a0 a
      _ = _ := by rw [one_div_pow]; field_simp
  have s := Finset.sum_le_sum point
  rw [←Finset.mul_sum] at s
  have h := s.trans (mul_le_mul_of_nonneg_left geom (by apply div_nonneg <;> linarith))
  norm_num at h
  calc
    _ ≤ _ := h
    _ = _ := by field_simp

end Erdos1052H2Mixed

end

/-! ## Component `Erdos1052_TripleSeed` -/

section

namespace Erdos1052TripleSeed

open Erdos1052Certificate Erdos1052SmoothTail

/-- Extra small composite divisors for the restricted triple-support seed. -/
def seedTerm (z j : ℕ) : ℕ :=
  let k := 2*j+2
  let q := 2^k*z-1
  if q%53=0 ∨ q%31=0 ∨ q%61=0 ∨ q%223=0 then 0 else rootTerm z k

def smallBill (z : ℕ) : ℕ :=
  (∑ j ∈ Finset.range 4, seedTerm z j) + up (3*scale) (256*z)

private def candidates : List ℕ := [15329,15809,16001,16097,16193,16481,16673,17729,17921,18401,18593,19073,19457,19553,19841,19937,20129,20897,21089,21377,21569,22433,22721,22817,23201,23297,23873,25121,25409,25601,25793,25889,26177,26561,26849,27329,27617,27809,28001,28097,28289,28961,29153,29537,29633,29921,30113,30497,30593,30689,30881,30977,31649]

private def sieveWitness : List ℕ := [1,5,11,7,19,1,5,1,1,1,7,5,1,11,1,41,5,7,37,17,47,5,107,13,7,1,5,1,43,59,131,5,1,53,1,11,5,79,7,1,29,5,19,1,1,7,5,1,1,13,1,5,7,17,73,37,5,11,1,7,1,5,13,1,109,1,5,47,11,29,17,5,23,7,1,13,5,1,1,11,7,5,1,1,149,83,5,7,13,1,11,5,37,127,7,23,5,41,29,19,97,5,1,151,17,1,5,1,7,1,1,5,11,1,13,7,5,1,19,31,1,5,7,11,113,1,5,13,1,7,1,5,1,1,11,1,5,19,17,53,13,5,1,7,1,11,5,59,1,1,7,5,1,13,1,17,5,7,1,1,1,5,1,1,7,71,5,11,83,139,1,5,17,109]

private theorem candidate_complete (i : Fin 174) :
    let z := 96*(i.val+159)+65
    z.Prime → z ∈ candidates := by
  have checked : ∀ j : Fin 174, let n := 96*(j.val+159)+65
                               let d := sieveWitness.getD j.val 1
                               n ∈ candidates ∨ (1<d ∧ d<n ∧ n%d=0) := by
    intro ⟨j,hj⟩
    dsimp only
    interval_cases j <;> decide +kernel
  dsimp only
  intro hp
  rcases checked i with h|⟨h1,hl,hd⟩
  · exact h
  · rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hd) with h|h <;> omega

set_option maxRecDepth 8192 in
private theorem cost_15329 : smallBill 15329 ≤ 21000 := by decide +kernel

set_option maxRecDepth 8192 in
private theorem cost_15809 : smallBill 15809 ≤ 21000 := by decide +kernel

set_option maxRecDepth 8192 in
private theorem cost_16001 : smallBill 16001 ≤ 21000 := by decide +kernel

set_option maxRecDepth 8192 in
private theorem cost_16097 : smallBill 16097 ≤ 21000 := by decide +kernel

set_option maxRecDepth 8192 in
private theorem cost_16193 : smallBill 16193 ≤ 21000 := by decide +kernel

set_option maxRecDepth 8192 in
private theorem cost_16481 : smallBill 16481 ≤ 21000 := by decide +kernel

set_option maxRecDepth 8192 in
private theorem cost_16673 : smallBill 16673 ≤ 21000 := by decide +kernel

set_option maxRecDepth 8192 in
private theorem cost_17729 : smallBill 17729 ≤ 21000 := by decide +kernel

set_option maxRecDepth 8192 in
private theorem cost_17921 : smallBill 17921 ≤ 21000 := by decide +kernel

set_option maxRecDepth 8192 in
private theorem cost_18401 : smallBill 18401 ≤ 21000 := by decide +kernel

set_option maxRecDepth 8192 in
private theorem cost_18593 : smallBill 18593 ≤ 21000 := by decide +kernel

set_option maxRecDepth 8192 in
private theorem cost_19073 : smallBill 19073 ≤ 21000 := by decide +kernel

set_option maxRecDepth 8192 in
private theorem cost_19457 : smallBill 19457 ≤ 21000 := by decide +kernel

set_option maxRecDepth 8192 in
private theorem cost_19553 : smallBill 19553 ≤ 21000 := by decide +kernel

set_option maxRecDepth 8192 in
private theorem cost_19841 : smallBill 19841 ≤ 21000 := by decide +kernel

set_option maxRecDepth 8192 in
private theorem cost_19937 : smallBill 19937 ≤ 21000 := by decide +kernel

set_option maxRecDepth 8192 in
private theorem cost_20129 : smallBill 20129 ≤ 21000 := by decide +kernel

set_option maxRecDepth 8192 in
private theorem cost_20897 : smallBill 20897 ≤ 21000 := by decide +kernel

set_option maxRecDepth 8192 in
private theorem cost_21089 : smallBill 21089 ≤ 21000 := by decide +kernel

set_option maxRecDepth 8192 in
private theorem cost_21377 : smallBill 21377 ≤ 21000 := by decide +kernel

set_option maxRecDepth 8192 in
private theorem cost_21569 : smallBill 21569 ≤ 21000 := by decide +kernel

set_option maxRecDepth 8192 in
private theorem cost_22433 : smallBill 22433 ≤ 21000 := by decide +kernel

set_option maxRecDepth 8192 in
private theorem cost_22721 : smallBill 22721 ≤ 21000 := by decide +kernel

set_option maxRecDepth 8192 in
private theorem cost_22817 : smallBill 22817 ≤ 21000 := by decide +kernel

set_option maxRecDepth 8192 in
private theorem cost_23201 : smallBill 23201 ≤ 21000 := by decide +kernel

set_option maxRecDepth 8192 in
private theorem cost_23297 : smallBill 23297 ≤ 21000 := by decide +kernel

set_option maxRecDepth 8192 in
private theorem cost_23873 : smallBill 23873 ≤ 21000 := by decide +kernel

set_option maxRecDepth 8192 in
private theorem cost_25121 : smallBill 25121 ≤ 21000 := by decide +kernel

set_option maxRecDepth 8192 in
private theorem cost_25409 : smallBill 25409 ≤ 21000 := by decide +kernel

set_option maxRecDepth 8192 in
private theorem cost_25601 : smallBill 25601 ≤ 21000 := by decide +kernel

set_option maxRecDepth 8192 in
private theorem cost_25793 : smallBill 25793 ≤ 21000 := by decide +kernel

set_option maxRecDepth 8192 in
private theorem cost_25889 : smallBill 25889 ≤ 21000 := by decide +kernel

set_option maxRecDepth 8192 in
private theorem cost_26177 : smallBill 26177 ≤ 21000 := by decide +kernel

set_option maxRecDepth 8192 in
private theorem cost_26561 : smallBill 26561 ≤ 21000 := by decide +kernel

set_option maxRecDepth 8192 in
private theorem cost_26849 : smallBill 26849 ≤ 21000 := by decide +kernel

set_option maxRecDepth 8192 in
private theorem cost_27329 : smallBill 27329 ≤ 21000 := by decide +kernel

set_option maxRecDepth 8192 in
private theorem cost_27617 : smallBill 27617 ≤ 21000 := by decide +kernel

set_option maxRecDepth 8192 in
private theorem cost_27809 : smallBill 27809 ≤ 21000 := by decide +kernel

set_option maxRecDepth 8192 in
private theorem cost_28001 : smallBill 28001 ≤ 21000 := by decide +kernel

set_option maxRecDepth 8192 in
private theorem cost_28097 : smallBill 28097 ≤ 21000 := by decide +kernel

set_option maxRecDepth 8192 in
private theorem cost_28289 : smallBill 28289 ≤ 21000 := by decide +kernel

set_option maxRecDepth 8192 in
private theorem cost_28961 : smallBill 28961 ≤ 21000 := by decide +kernel

set_option maxRecDepth 8192 in
private theorem cost_29153 : smallBill 29153 ≤ 21000 := by decide +kernel

set_option maxRecDepth 8192 in
private theorem cost_29537 : smallBill 29537 ≤ 21000 := by decide +kernel

set_option maxRecDepth 8192 in
private theorem cost_29633 : smallBill 29633 ≤ 21000 := by decide +kernel

set_option maxRecDepth 8192 in
private theorem cost_29921 : smallBill 29921 ≤ 21000 := by decide +kernel

set_option maxRecDepth 8192 in
private theorem cost_30113 : smallBill 30113 ≤ 21000 := by decide +kernel

set_option maxRecDepth 8192 in
private theorem cost_30497 : smallBill 30497 ≤ 21000 := by decide +kernel

set_option maxRecDepth 8192 in
private theorem cost_30593 : smallBill 30593 ≤ 21000 := by decide +kernel

set_option maxRecDepth 8192 in
private theorem cost_30689 : smallBill 30689 ≤ 21000 := by decide +kernel

set_option maxRecDepth 8192 in
private theorem cost_30881 : smallBill 30881 ≤ 21000 := by decide +kernel

set_option maxRecDepth 8192 in
private theorem cost_30977 : smallBill 30977 ≤ 21000 := by decide +kernel

set_option maxRecDepth 8192 in
private theorem cost_31649 : smallBill 31649 ≤ 21000 := by decide +kernel

theorem finite_seed_certificate :
    ∀ i : Fin 174, let z := 96*(i.val+159)+65
                  z.Prime → smallBill z ≤ 21000 := by
  intro i
  dsimp only
  intro hp
  have h := candidate_complete i hp
  let z := 96*(i.val+159)+65
  change z ∈ candidates at h
  change smallBill z ≤ 21000
  generalize z = v at h ⊢
  simp only [candidates, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  exacts [cost_15329,cost_15809,cost_16001,cost_16097,cost_16193,cost_16481,cost_16673,cost_17729,cost_17921,cost_18401,cost_18593,cost_19073,cost_19457,cost_19553,cost_19841,cost_19937,cost_20129,cost_20897,cost_21089,cost_21377,cost_21569,cost_22433,cost_22721,cost_22817,cost_23201,cost_23297,cost_23873,cost_25121,cost_25409,cost_25601,cost_25793,cost_25889,cost_26177,cost_26561,cost_26849,cost_27329,cost_27617,cost_27809,cost_28001,cost_28097,cost_28289,cost_28961,cost_29153,cost_29537,cost_29633,cost_29921,cost_30113,cost_30497,cost_30593,cost_30689,cost_30881,cost_30977,cost_31649]

private theorem seed_exclude_of_odd_cofactor {q a b t : ℕ}
    (hp : q.Prime) (hq : 2 < q) (hfac : q - 1 = b * t)
    (ht : Odd t) (hb : b ∣ a) : ¬ q ∣ 2 ^ a + 1 := by
  let : Fact q.Prime := ⟨hp⟩
  let : Fact (2 < q) := ⟨hq⟩
  have h2 : (2 : ZMod q) ≠ 0 := by
    intro hz
    have hdiv : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using hz)
    exact (not_le_of_gt hq) (Nat.le_of_dvd (by decide) hdiv)
  obtain ⟨c, rfl⟩ := hb
  intro hd
  have h := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at h
  have hneg : (2 : ZMod q) ^ (b * c) = -1 := eq_neg_of_add_eq_zero_left h
  have he : (b * c) * t = (q - 1) * c := by rw [hfac]; ac_rfl
  apply ZMod.neg_one_ne_one (n := q)
  calc
    (-1 : ZMod q) = (-1 : ZMod q) ^ t := ht.neg_one_pow.symm
    _ = ((2 : ZMod q) ^ (b * c)) ^ t := by rw [hneg]
    _ = ((2 : ZMod q) ^ (q - 1)) ^ c := by rw [← pow_mul, he, pow_mul]
    _ = 1 := by rw [ZMod.pow_card_sub_one_eq_one h2, one_pow]

private theorem seed_prime_one_mod_32 {q a : ℕ}
    (hp : q.Prime) (hq : 2 < q) (ha : 16 ∣ a) (hseed : q ∣ 2 ^ a + 1) :
    32 ∣ q - 1 := by
  by_contra h32
  have exclude (b t : ℕ) (hf : q - 1 = b * t)
      (ht : Odd t) (hb : b ∣ a) : False :=
    seed_exclude_of_odd_cofactor hp hq hf ht hb hseed
  by_cases h16 : 16 ∣ q - 1
  · exact exclude 16 ((q - 1) / 16) (by omega) (Nat.odd_iff.mpr (by omega)) (by omega)
  by_cases h8 : 8 ∣ q - 1
  · exact exclude 8 ((q - 1) / 8) (by omega) (Nat.odd_iff.mpr (by omega)) (by omega)
  by_cases h4 : 4 ∣ q - 1
  · exact exclude 4 ((q - 1) / 4) (by omega) (Nat.odd_iff.mpr (by omega)) (by omega)
  by_cases h2 : 2 ∣ q - 1
  · exact exclude 2 ((q - 1) / 2) (by omega) (Nat.odd_iff.mpr (by omega)) (by omega)
  exact exclude 1 (q - 1) (by simp) (Nat.odd_iff.mpr (by omega)) (one_dvd a)

theorem large_seed_fiber {z : ℕ} (hz : 32000 ≤ z) (Q : Finset ℕ) (k : ℕ → ℕ)
    (hpos : ∀ q ∈ Q, 1 ≤ k q) (heven : ∀ q ∈ Q, Even (k q))
    (hval : ∀ q ∈ Q, q+1=2^(k q)*z) :
    ∑ q ∈ Q, 2/((q:ℚ)-1) ≤ 2/(3*(32000-1)) := by
  let j (q : ℕ) := k q/2
  have hk (q : ℕ) (hq : q ∈ Q) : 1 ≤ j q := by
    obtain ⟨m,hm⟩ := heven q hq
    dsimp [j]
    have := hpos q hq
    omega
  have hv (q : ℕ) (hq : q ∈ Q) : q+1 = 4^(j q)*z := by
    rw [hval q hq]
    obtain ⟨m,hm⟩ := heven q hq
    have ee : k q = 2*j q := by dsimp [j]; omega
    rw [ee, pow_mul]
    rfl
  have hm := index_geometric_sum 4 1 (by decide) Q j (fiber_indices_injective 4 z Q j hv) hk
  norm_num at hm
  have hzq : (32000:ℚ) ≤ z := by exact_mod_cast hz
  have hweight : 0 ≤ 2/((z:ℚ)-1) := by apply div_nonneg <;> linarith
  have hcap (q : ℕ) (hq : q∈Q) : 2/((q:ℚ)-1) ≤ (2/((z:ℚ)-1)) * (1/4:ℚ)^(j q) := by
    have hh := Nat.pow_le_pow_right (by decide : 0 < 4) (hk q hq)
    have hp : (4:ℚ) ≤ (4:ℚ)^(j q) := by exact_mod_cast hh
    have eq : (q:ℚ)+1 = (4:ℚ)^(j q)*(z:ℚ) := by exact_mod_cast hv q hq
    have dz : 0 < (z:ℚ)-1 := by linarith
    have d : (4:ℚ)^(j q)*((z:ℚ)-1) ≤ (q:ℚ)-1 := by nlinarith only [eq,hp]
    have d0 : 0 < (4:ℚ)^(j q)*((z:ℚ)-1) := mul_pos (by positivity) dz
    calc
      _ ≤ 2/((4:ℚ)^(j q)*((z:ℚ)-1)) := div_le_div_of_nonneg_left (by norm_num) d0 d
      _ = _ := by rw [one_div_pow]; simp [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
  have ht := Finset.sum_le_sum hcap
  rw [← Finset.mul_sum] at ht
  have hle : 2/((z:ℚ)-1) ≤ 2/(32000-1) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  calc
    _ ≤ _ := ht
    _ ≤ (2/((z:ℚ)-1))*(1/3) := mul_le_mul_of_nonneg_left hm hweight
    _ ≤ (2/(32000-1))*(1/3) := mul_le_mul_of_nonneg_right hle (by norm_num)
    _ = _ := by norm_num

private theorem small_even_fiber (z : ℕ) (Q : Finset ℕ) (k : ℕ → ℕ)
    (hpri : ∀ q ∈ Q, q.Prime ∧ 2223 ≤ q)
    (hke : ∀ q ∈ Q, k q % 2=0) (hk : ∀ q ∈ Q, 1≤k q ∧ k q ≤ 8)
    (hval : ∀ q ∈ Q, q+1=2^(k q)*z) :
    ∑ q ∈ Q, pathWeight q ≤ ((∑ j ∈ Finset.range 4, seedTerm z j : ℕ):ℚ)/scale := by
  classical
  let f := fun q => (k q-2)/2
  have he (q : ℕ) (hq : q∈Q) : 2*f q+2=k q := by
    dsimp [f]
    have h := hk q hq
    have h' := hke q hq
    omega
  have hi : Set.InjOn f ↑Q := by
    intro q hq p hp hh
    have h1 := he q hq
    rw [hh, he p hp] at h1
    have hv := hval q hq
    rw [←h1, ←hval p hp] at hv
    omega
  have hs : Q.image f ⊆ Finset.range 4 := by
    intro j hj
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hj
    apply Finset.mem_range.mpr
    have := hk q hq
    have := he q hq
    omega
  have point (q : ℕ) (hq : q∈Q) :
      pathWeight q ≤ ((seedTerm z (f q) : ℕ):ℚ)/scale := by
    have hv : 2^(k q)*z-1=q := by have := hval q hq; omega
    have h := hpri q hq
    have nondiv (b : ℕ) (hb : 1<b ∧ b<2223) : q%b ≠ 0 := by
      intro e
      rcases (Nat.dvd_prime h.1).mp (Nat.dvd_of_mod_eq_zero e) with e|e <;> omega
    simp [pathWeight,seedTerm,rootTerm,he q hq,hv,nondiv 53 (by decide),nondiv 31 (by decide),
      nondiv 61 (by decide),nondiv 223 (by decide),h.2,possible_of_large_prime h.1 h.2]
  have hs1 := Finset.sum_le_sum point
  rw [← Finset.sum_div] at hs1
  have hmono : (∑ q ∈ Q, seedTerm z (f q)) ≤ ∑ j ∈ Finset.range 4, seedTerm z j := by
    rw [← Finset.sum_image (f:=fun j => seedTerm z j) hi]
    exact Finset.sum_le_sum_of_subset hs
  exact hs1.trans (div_le_div_of_nonneg_right (by exact_mod_cast hmono) scale_pos.le)

private theorem round_up (n d : ℕ) (hd : 0 < d) : (n:ℚ)/d ≤ (up n d : ℕ) := by
  have hm := Nat.div_add_mod (n+d-1) d
  have ht := Nat.mod_lt (n+d-1) hd
  have hn : n ≤ up n d * d := by
    unfold up
    rw [Nat.mul_comm]
    omega
  apply (div_le_iff₀ (by exact_mod_cast hd)).mpr
  exact_mod_cast hn

/-- Uniform cost of all endpoints with odd part z for the larger triple-support seed. -/
theorem seed_mass_bound {z a : ℕ} (hz : 15292≤z) (hzp : z.Prime) (hzm : z%3=2)
    (ha : 16 ∣ a) (hseed : z ∣ 2^a+1)
    (Q : Finset ℕ) (k : ℕ → ℕ)
    (hp : ∀ q ∈ Q, q.Prime ∧ 2223≤q ∧ q%3=1)
    (hk : ∀ q ∈ Q, 1≤k q) (hval : ∀ q ∈ Q, q+1=2^(k q)*z) :
    ∑ q ∈ Q, pathWeight q ≤ (21:ℚ)/10^6 := by
  classical
  have hpar (q : ℕ) (hq : q∈Q) : k q % 2=0 :=
    (exp_parity (hval q hq) (hp q hq).2.2).2 hzm
  have hw (T : Finset ℕ) : ∑ q ∈ T, pathWeight q ≤ ∑ q ∈ T, 2/((q:ℚ)-1) :=
    Finset.sum_le_sum fun _ _ => min_le_right _ _
  by_cases hlarge : 32000≤z
  · exact ((hw Q).trans (large_seed_fiber hlarge Q k hk
      (fun q hq => even_iff_two_dvd.mpr (Nat.dvd_of_mod_eq_zero (hpar q hq))) hval)).trans (by norm_num)
  have h32 := seed_prime_one_mod_32 hzp (by omega) ha hseed
  let i : Fin 174 := ⟨z/96-159, by omega⟩
  have hi : 96*(i.val+159)+65=z := by dsimp [i]; omega
  have hb := finite_seed_certificate i
  dsimp only at hb
  rw [hi] at hb
  have hbill := hb hzp
  let L := Q.filter (fun q => k q≤8)
  let H := Q.filter (fun q => ¬k q≤8)
  have low := small_even_fiber z L k (fun q hq => ⟨(hp q (Finset.mem_filter.mp hq).1).1,
    (hp q (Finset.mem_filter.mp hq).1).2.1⟩) (fun q hq => hpar q (Finset.mem_filter.mp hq).1)
    (fun q hq => ⟨hk q (Finset.mem_filter.mp hq).1,(Finset.mem_filter.mp hq).2⟩)
    (fun q hq => hval q (Finset.mem_filter.mp hq).1)
  have high := (hw H).trans (Erdos1052TwoSeed.seed_exponent_tail z (by omega) H k
    (fun q hq => by have := (Finset.mem_filter.mp hq).2; omega)
    (fun q hq => hval q (Finset.mem_filter.mp hq).1))
  have hround : (3:ℚ)/(2^8*(z:ℚ)) ≤ (up (3*scale) (256*z):ℚ)/scale := by
    apply (le_div_iff₀ scale_pos).mpr
    have h := round_up (3*scale) (256*z) (by positivity)
    push_cast at h
    rw [show (2:ℚ)^8 = 256 by norm_num, div_mul_eq_mul_div]
    exact h
  have hbq : ((smallBill z:ℕ):ℚ)/scale ≤ (21:ℚ)/10^6 := by
    apply (div_le_iff₀ scale_pos).mpr
    norm_num [scale]
    exact_mod_cast hbill
  have sp := Finset.sum_filter_add_sum_filter_not Q (fun q => k q≤8) pathWeight
  change (∑ q ∈ L, pathWeight q) + ∑ q ∈ H, pathWeight q = _ at sp
  rw [←sp]
  apply le_trans _ hbq
  unfold smallBill
  rw [Nat.cast_add,add_div]
  exact add_le_add low (high.trans hround)

end Erdos1052TripleSeed

end

/-! ## Component `MixedBound` -/

section

namespace Erdos1052H2Mixed
open Erdos1052Certificate Erdos1052SmoothTail Erdos1052H2Supply Erdos1052H2Supply.Support Erdos1052H2Two

/-- A necessary inequality for the cost in the two variable linear fibers. -/
theorem costs_necessary {n z w : ℕ} {S : Finset ℕ} {zc wc : ℚ}
    (perf : ByUnitaryProduct n) (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (G : SimpleGraphInputs n S) (hs : S={3967,w,z})
    (hz : 15292≤z) (hw : 15292≤w) (ne : z≠w) (hb : 32≤padicValNat 2 n)
    (zb : ∀ F : Finset ℕ, F ⊆ roots n \ special →
      (∀ q∈F, q+1=2^(rootIndex q)*z) → ∑ q∈F,pathWeight q ≤ zc)
    (wb : ∀ F : Finset ℕ, F ⊆ roots n \ special →
      (∀ q∈F, q+1=2^(rootIndex q)*w) → ∑ q∈F,pathWeight q ≤ wc) :
    (4422:ℚ)/10^8 < wc+zc := by
  have zp := ((hS z).mp (hs ▸ by simp)).1
  have wp := ((hS w).mp (hs ▸ by simp)).1
  let Q := roots n \ special
  have dat := fun q (hq : q∈Q) => generic_root_data G hq
  have bill := Erdos1052Triple.all_three_costs hz hw ne zp wp Q rootOddPart rootIndex
    (fun q h => ⟨(dat q h).1,(dat q h).2.1,(dat q h).2.2.1⟩)
    (fun q h => (dat q h).2.2.2.1) (fun q h => (dat q h).2.2.2.2.2.1) zb wb
    (fun q h s hp hd => hs ▸ (dat q h).2.2.2.2.2.2 s hp hd)
  rw [Erdos1052Four.primary_values.1,Erdos1052Four.primary_values.2] at bill
  have gb := generic_forest_budget G pathWeight (fun r hr l hl => pathWeight_bound r l
    (Nat.prime_of_mem_primeFactors (mem_simple (mem_vertex (roots_subset n hr))).1).one_lt hl)
  have hhi := gb.trans (add_le_add bill special_path_bound)
  have wz : w≠z := Ne.symm ne
  have wr : 3967≠w := by omega
  have zr : 3967≠z := by omega
  have hm : ∀ p∈S,3967≤p := by
    intro p hp
    simp only [hs, Finset.mem_insert,Finset.mem_singleton] at hp
    omega
  have low := mass_needed perf hS G.seven_mem hm (by simp [hs,wr,zr,wz]) hb
  norm_num [scale] at low hhi
  linarith only [low,hhi]

theorem mixed_w_lt {n z w : ℕ} {S : Finset ℕ}
    (perf : ByUnitaryProduct n) (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (G : SimpleGraphInputs n S) (hs : S={3967,w,z})
    (hz : 15292≤z) (hw : 15292≤w) (ne : z≠w) (zm : z%3=2) (wm : w%3=1)
    (ha : 16 ∣ padicValNat 2 n) (hb : 32≤padicValNat 2 n)
    (seed : z∣2^padicValNat 2 n+1) : w<57600 := by
  have zp := ((hS z).mp (hs ▸ by simp)).1
  have dat := fun q (hq : q∈roots n \ special) => generic_root_data G hq
  have h := costs_necessary perf hS G hs hz hw ne hb
    (fun F sub hv => Erdos1052TripleSeed.seed_mass_bound hz zp zm ha seed F rootIndex
      (fun q h => ⟨(dat q (sub h)).1,(dat q (sub h)).2.1,(dat q (sub h)).2.2.1⟩)
      (fun q h => (dat q (sub h)).2.2.2.1) hv)
    (fun F sub hv => linear_odd (by omega : 2≤w) F rootIndex
      (fun q h => (exp_parity (hv q h) (dat q (sub h)).2.2.1).1 wm) hv)
  by_contra! high
  have wq : (57600:ℚ) ≤ w := by exact_mod_cast high
  have up : 4/(3*((w:ℚ)-1)) ≤ 4/(3*(57600-1)) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  norm_num at h up
  linarith only [h,up]

end Erdos1052H2Mixed

end

/-! ## Component `Erdos1052_MixedOdd` -/

section

namespace Erdos1052MixedOdd
open Erdos1052Certificate Erdos1052SmoothTail

/-! Rounded reciprocal-mass certificate for the 1 (mod 3) repeater. -/
def screenDivisors : List ℕ := [5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251]

def screen (q : ℕ) : Bool := screenDivisors.all fun b => q%b != 0

theorem screen_prime {q : ℕ} (hp : q.Prime) (hq : 2223≤q) : screen q = true := by
  apply List.all_eq_true.mpr
  intro b hb
  have check : screenDivisors.all (fun n => decide (1<n ∧ n<2223)) = true := by decide +kernel
  have v := of_decide_eq_true (List.all_eq_true.mp check b hb)
  simp only [bne_iff_ne]
  intro e
  rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero e) with h|h <;> omega

def oddTerm (w j : ℕ) : ℕ :=
  let q := 2^(2*j+1)*w-1
  if 2223 ≤ q ∧ screen q = true then cap 3 q else 0

def oddBill (w : ℕ) : ℕ :=
  (∑ j ∈ Finset.range 6, oddTerm w j) + up (3*scale) (2048*w)

private theorem low_odd_fiber {u : ℕ} (Q : Finset ℕ) (k : ℕ → ℕ)
    (hval : ∀ q ∈ Q, q+1 = 2^(k q)*u)
    (hpri : ∀ q ∈ Q, q.Prime ∧ 2223 ≤ q)
    (hodd : ∀ q ∈ Q, k q % 2 = 1) (hk : ∀ q ∈ Q, k q ≤ 11) :
    ∑ q ∈ Q, pathWeight q ≤ ((∑ j ∈ Finset.range 6, oddTerm u j : ℕ):ℚ)/scale := by
  classical
  let f := fun q => k q / 2
  have he (q : ℕ) (hq : q ∈ Q) : 2*(f q)+1 = k q := by
    dsimp [f]
    have := hodd q hq
    omega
  have hi : Set.InjOn f ↑Q := by
    intro q hq p hp hh
    have h1 := he q hq
    rw [hh, he p hp] at h1
    have hv := hval q hq
    rw [←h1, ←hval p hp] at hv
    omega
  have hs : Q.image f ⊆ Finset.range 6 := by
    intro j hj
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hj
    apply Finset.mem_range.mpr
    have := hk q hq
    dsimp [f]
    omega
  have point (q : ℕ) (hq : q ∈ Q) :
      pathWeight q ≤ ((oddTerm u (f q) : ℕ):ℚ)/scale := by
    have hv : 2^(k q)*u-1 = q := by have := hval q hq; omega
    have hh := hpri q hq
    simp [pathWeight,oddTerm,he q hq,hv,hh.2,screen_prime hh.1 hh.2]
  have hs1 := Finset.sum_le_sum point
  rw [← Finset.sum_div] at hs1
  have hmono : (∑ q ∈ Q, oddTerm u (f q)) ≤ ∑ j ∈ Finset.range 6, oddTerm u j := by
    rw [← Finset.sum_image (f:=fun j => oddTerm u j) hi]
    exact Finset.sum_le_sum_of_subset hs
  exact hs1.trans (div_le_div_of_nonneg_right (by exact_mod_cast hmono) scale_pos.le)

private theorem odd_exponent_tail (u : ℕ) (hu : 1 ≤ u) (Q : Finset ℕ) (k : ℕ → ℕ)
    (hk : ∀ q ∈ Q, 12 ≤ k q) (hval : ∀ q ∈ Q, q+1=2^(k q)*u) :
    ∑ q ∈ Q, 2/((q:ℚ)-1) ≤ 3/(2^11*(u:ℚ)) := by
  have hg := index_geometric_sum 2 12 (by decide) Q k (fiber_indices_injective 2 u Q k hval) hk
  norm_num at hg
  have huq : (0:ℚ)<u := by exact_mod_cast hu
  have hcap (q : ℕ) (hq : q∈Q) : 2/((q:ℚ)-1) ≤ (3/(u:ℚ)) * (1/2:ℚ)^(k q) := by
    have hs : 3 ≤ k q := (by decide : 3≤12).trans (hk q hq)
    have hp := Nat.pow_le_pow_right (by decide : 0 < 2) hs
    have hl := Nat.mul_le_mul hp hu
    have ql : 8 ≤ q+1 := (hval q hq) ▸ hl
    have hq' : (7:ℚ) ≤ q := by exact_mod_cast (show 7≤q by omega)
    have he : (q:ℚ)+1 = (2:ℚ)^(k q)*(u:ℚ) := by exact_mod_cast hval q hq
    have hr : (3/(u:ℚ)) * (1/2:ℚ)^(k q) = 3/((q:ℚ)+1) := by
      rw [he, one_div_pow]
      simp [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
    rw [hr, div_le_div_iff₀ (by linarith) (by linarith)]
    linarith
  have ht := Finset.sum_le_sum hcap
  rw [← Finset.mul_sum] at ht
  calc
    _ ≤ _ := ht
    _ ≤ (3/(u:ℚ)) * (1/2048) := mul_le_mul_of_nonneg_left hg (by positivity)
    _ = _ := by norm_num; ring

private theorem round_up (n d : ℕ) (hd : 0 < d) : (n:ℚ)/d ≤ (up n d : ℕ) := by
  have hm := Nat.div_add_mod (n+d-1) d
  have ht := Nat.mod_lt (n+d-1) hd
  have hn : n ≤ up n d * d := by
    unfold up
    rw [Nat.mul_comm]
    omega
  apply (div_le_iff₀ (by exact_mod_cast hd)).mpr
  exact_mod_cast hn

/-- A finite prime-aware upper bound for the odd binary-exponent fiber of w. -/
theorem odd_fiber_numeric {w : ℕ} (hw : 15292≤w) (hm : w%3=1)
    (Q : Finset ℕ) (k : ℕ → ℕ)
    (hp : ∀ q∈Q, q.Prime ∧ 2223≤q ∧ q%3=1)
    (hval : ∀ q∈Q, q+1=2^(k q)*w) :
    ∑ q∈Q, pathWeight q ≤ (oddBill w:ℚ)/scale := by
  classical
  let L := Q.filter (fun q => k q≤11)
  let H := Q.filter (fun q => ¬k q≤11)
  have low := low_odd_fiber L k (fun q hq => hval q (Finset.mem_filter.mp hq).1)
    (fun q hq => ⟨(hp q (Finset.mem_filter.mp hq).1).1,(hp q (Finset.mem_filter.mp hq).1).2.1⟩)
    (fun q hq => (exp_parity (hval q (Finset.mem_filter.mp hq).1) (hp q (Finset.mem_filter.mp hq).1).2.2).1 hm)
    (fun q hq => (Finset.mem_filter.mp hq).2)
  have hpath : ∑ q ∈ H, pathWeight q ≤ ∑ q ∈ H, 2/((q:ℚ)-1) :=
    Finset.sum_le_sum fun _ _ => min_le_right _ _
  have high := hpath.trans (odd_exponent_tail w (by omega) H k
    (fun q hq => by have := (Finset.mem_filter.mp hq).2; omega)
    (fun q hq => hval q (Finset.mem_filter.mp hq).1))
  have hround : (3:ℚ)/(2^11*(w:ℚ)) ≤ (up (3*scale) (2048*w):ℚ)/scale := by
    apply (le_div_iff₀ scale_pos).mpr
    have h := round_up (3*scale) (2048*w) (by positivity)
    push_cast at h
    rw [show (2:ℚ)^11 = 2048 by norm_num, div_mul_eq_mul_div]
    exact h
  have sp := Finset.sum_filter_add_sum_filter_not Q (fun q => k q≤11) pathWeight
  change (∑ q ∈ L, pathWeight q) + ∑ q ∈ H, pathWeight q = _ at sp
  rw [←sp]
  unfold oddBill
  rw [Nat.cast_add,add_div]
  exact add_le_add low (high.trans hround)

end Erdos1052MixedOdd

end

/-! ## Component `MixedCost` -/

section

namespace Erdos1052H2Mixed
open Erdos1052Certificate Erdos1052H2Supply Erdos1052H2Supply.Support Erdos1052H2Two Erdos1052MixedOdd

theorem necessary_table_cost {n z w : ℕ} {S : Finset ℕ}
    (perf : ByUnitaryProduct n) (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (G : SimpleGraphInputs n S) (hs : S={3967,w,z})
    (hz : 15292≤z) (hw : 15292≤w) (ne : z≠w) (zm : z%3=2) (wm : w%3=1)
    (ha : 16∣padicValNat 2 n) (hb : 32≤padicValNat 2 n)
    (seed : z∣2^padicValNat 2 n+1)
    (hcap : ∏ p∈S, (((p:ℚ)+1)/((p:ℚ)-2-(S.card:ℚ))) ≤ 2101/2097) :
    (4422:ℚ)/10^8 < (oddBill w:ℚ)/scale +
      min (21/10^6) (1633/(9*4160448)-2/(3*((w:ℚ)-1))) := by
  have zp := ((hS z).mp (hs ▸ by simp)).1
  have dat := fun q (hq : q∈roots n \ special) => generic_root_data G hq
  apply costs_necessary perf hS G hs hz hw ne hb
  · intro F sub hv
    have pv := fun q (h : q∈F) => (dat q (sub h)).1
    have md := fun q (h : q∈F) => (dat q (sub h)).2.2.1
    have pk := fun q (h : q∈F) => (dat q (sub h)).2.2.2.1
    apply le_min
    · exact Erdos1052TripleSeed.seed_mass_bound hz zp zm ha seed F rootIndex
        (fun q h => ⟨pv q h,(dat q (sub h)).2.1,md q h⟩) pk hv
    · have joint := Erdos1052Triple.paired_weights hz hw ne hs hcap
      have evenk (q : ℕ) (h : q∈F) : Even (rootIndex q) :=
        even_iff_two_dvd.mpr (Nat.dvd_of_mod_eq_zero ((exp_parity (hv q h) (md q h)).2 zm))
      have e := Erdos1052Triple.linear_even (by omega : 2≤z) F rootIndex pk evenk hv
      have m : ∑ q∈F,pathWeight q ≤ ∑ q∈F,2/((q:ℚ)-1) := Finset.sum_le_sum (fun _ _ => min_le_right _ _)
      linarith only [m,e,joint]
  · intro F sub hv
    exact odd_fiber_numeric hw wm F rootIndex
      (fun q h => ⟨(dat q (sub h)).1,(dat q (sub h)).2.1,(dat q (sub h)).2.2.1⟩) hv

end Erdos1052H2Mixed

end

/-! ## Component `Erdos1052_PrimePairs` -/

section

/-! The 505 possible prime values `w` for which the mandatory supplier
`2*w-1` is also prime. The proof uses only arithmetic computed by the Lean
kernel. Throughout the interval, every composite in either position has a
prime factor below 340. Coprimality with 340! tests both positions at once. -/
namespace Erdos1052PrimePairs

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
def candidates : List ℕ := [
    15319, 15331, 15349, 15391, 15427, 15541, 15619, 15661, 15667, 15679, 15739, 15787,
    15937, 15991, 16087, 16189, 16249, 16267, 16417, 16519, 16651, 16729, 16747, 16879,
    16981, 17029, 17107, 17137, 17191, 17257, 17449, 17491, 17659, 17761, 17839, 17989,
    18049, 18121, 18217, 18229, 18397, 18439, 18451, 18457, 18637, 18661, 18679, 18787,
    18859, 18979, 19141, 19231, 19417, 19477, 19489, 19609, 19687, 19699, 19867, 20047,
    20089, 20107, 20347, 20407, 20509, 20611, 20641, 20707, 20809, 20947, 21031, 21169,
    21187, 21397, 21481, 21559, 21589, 21601, 21661, 21787, 21799, 21817, 21859, 22027,
    22051, 22111, 22129, 22147, 22447, 22531, 22669, 22717, 22741, 22777, 22807, 22921,
    23011, 23071, 23131, 23431, 23497, 23509, 23581, 23677, 23761, 23767, 23827, 23857,
    23869, 23899, 23929, 24061, 24097, 24169, 24337, 24379, 24391, 24517, 24631, 24697,
    24709, 24799, 24841, 24979, 25111, 25171, 25189, 25411, 25447, 25579, 25609, 25621,
    25741, 25759, 25819, 26029, 26041, 26119, 26161, 26227, 26251, 26407, 26431, 26479,
    26539, 26557, 26641, 26701, 26959, 27061, 27067, 27091, 27109, 27211, 27259, 27271,
    27337, 27361, 27487, 27529, 27691, 27751, 27817, 27919, 27961, 27967, 28027, 28051,
    28057, 28099, 28201, 28219, 28351, 28387, 28411, 28429, 28447, 28537, 28549, 28597,
    28621, 28687, 28729, 28927, 29077, 29209, 29221, 29269, 29287, 29347, 29527, 29599,
    29611, 29641, 29671, 29917, 30109, 30169, 30187, 30319, 30367, 30469, 30529, 30577,
    30631, 30649, 30781, 30829, 30841, 30859, 30931, 31069, 31237, 31249, 31267, 31327,
    31387, 31657, 31699, 31771, 31849, 31891, 31957, 32077, 32119, 32191, 32257, 32359,
    32587, 32647, 32707, 32719, 32749, 32779, 32839, 32941, 33151, 33181, 33301, 33349,
    33427, 33487, 33529, 33577, 33637, 33739, 33769, 33871, 33889, 33967, 33997, 34057,
    34141, 34261, 34369, 34501, 34537, 34729, 34747, 34849, 34939, 35059, 35089, 35149,
    35251, 35311, 35461, 35491, 35617, 35671, 35677, 35797, 35911, 36037, 36241, 36307,
    36451, 36469, 36571, 36709, 36739, 36781, 36847, 37039, 37159, 37189, 37357, 37507,
    37567, 37591, 37861, 37897, 37957, 38167, 38281, 38299, 38377, 38569, 38821, 39079,
    39097, 39139, 39439, 39451, 39667, 39679, 39769, 39829, 39847, 39901, 39937, 40039,
    40087, 40111, 40237, 40351, 40357, 40459, 40507, 40591, 40759, 40819, 40927, 41011,
    41077, 41131, 41281, 41491, 41539, 41611, 41617, 41719, 41809, 41851, 41887, 42061,
    42157, 42337, 42349, 42397, 42457, 42649, 42667, 42727, 42859, 42967, 43177, 43207,
    43591, 43627, 43669, 43711, 43717, 43759, 43777, 43987, 44059, 44089, 44119, 44131,
    44257, 44371, 44449, 44497, 44647, 44917, 44959, 45061, 45541, 45691, 45697, 45757,
    45979, 46021, 46279, 46381, 46411, 46447, 46471, 46549, 46567, 46747, 46819, 46957,
    47017, 47059, 47137, 47161, 47221, 47287, 47389, 47419, 47497, 47629, 47659, 47701,
    47791, 47809, 47857, 47869, 48049, 48079, 48091, 48247, 48259, 48487, 48541, 48589,
    48751, 48781, 48889, 48907, 49009, 49369, 49477, 49639, 49789, 49831, 49939, 50077,
    50119, 50311, 50581, 50587, 50599, 50647, 50671, 50767, 50821, 50989, 51001, 51031,
    51061, 51109, 51151, 51169, 51199, 51217, 51241, 51421, 51439, 51679, 51787, 51829,
    51907, 51991, 52027, 52057, 52081, 52237, 52387, 52627, 52639, 52807, 52837, 52957,
    52999, 53017, 53149, 53161, 53269, 53377, 53401, 53479, 53527, 53551, 53569, 53791,
    53857, 53881, 53887, 54151, 54277, 54319, 54601, 54679, 54721, 54727, 54799, 54949,
    55009, 55117, 55219, 55291, 55411, 55441, 55609, 55819, 55849, 55987, 56131, 56149,
    56311, 56509, 56671, 56779, 57037, 57097, 57139, 57301, 57331, 57457, 57487, 57529,
    57559]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def modulus : ℕ := 5100864472103711080930193283927293363034467198288537603946858243798113070849885229213136372954649899020351011761059778806133788936493577434500361683415188982472401346338884861141422740713138880590833811293694271365431210201323723370857438895402320411929506183969598863382952818389369235832500911641281417808599643869688726988699026312600541139182490611593239476045067552375315738712391517997520501623882216426473863468587538818060875218240504105205706947492365188106425431862641010474387420418554164289649410408629854298787786204180850445367165509339805260836237886088058511128061771315622325534263276929061018352747735327201401241600000000000000000000000000000000000000000000000000000000000000000000000000000000000

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem modulus_eq : modulus = Nat.factorial 340 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def generated : List ℕ :=
  ((List.range 7051).map (fun j => 15295+6*j)).filter
    (fun w => Nat.gcd (w*(2*w-1)) modulus == 1)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
set_option maxHeartbeats 20000000 in
private theorem table : generated = candidates := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem coprime_test {p : ℕ} (hp : 340 < p) (hh : p < 115200) :
    p.Coprime (Nat.factorial 340) ↔ p.Prime := by
  constructor
  · intro h
    have hm := (Nat.coprime_factorial_iff (by omega : p ≠ 1)).mp h
    by_contra hn
    have d := Nat.minFac_sq_le_self (by omega : 0<p) hn
    have sq := Nat.pow_le_pow_left (show 341 ≤ p.minFac by omega) 2
    omega
  · intro h
    exact h.coprime_factorial_of_lt hp

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
/-- Membership is precisely the range, congruence, and pair of primality tests. -/
theorem mem_candidates_iff {w : ℕ} : w ∈ candidates ↔
    15292 ≤ w ∧ w < 57600 ∧ w%3=1 ∧ w.Prime ∧ (2*w-1).Prime := by
  rw [←table]
  simp only [generated,List.mem_filter,List.mem_map,List.mem_range,beq_iff_eq]
  constructor
  · rintro ⟨⟨j,hj,rfl⟩,h⟩
    let p := 15295+6*j
    change Nat.gcd (p*(2*p-1)) modulus = 1 at h
    rw [modulus_eq] at h
    have both : p.Coprime (Nat.factorial 340) ∧ (2*p-1).Coprime (Nat.factorial 340) :=
      Nat.coprime_mul_iff_left.mp h
    have small : 15292 ≤ p ∧ p < 57600 ∧ p%3=1 := by dsimp [p]; omega
    exact ⟨small.1,small.2.1,small.2.2,(coprime_test (by omega : 340 < p) (by omega)).mp both.1,
      (coprime_test (by omega : 340 < 2*p-1) (by omega)).mp both.2⟩
  · rintro ⟨hl,hh,hm,hp,hq⟩
    have odd := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    have idx : 15295+6*((w-15295)/6) = w := by omega
    have hc := (hp.coprime_factorial_of_lt (by omega : 340<w)).mul_left
      (hq.coprime_factorial_of_lt (by omega : 340<2*w-1))
    exact ⟨⟨(w-15295)/6, by omega,idx⟩,modulus_eq ▸ hc⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem candidates_complete {w : ℕ} (hl : 15292≤w) (hh : w<57600)
    (hm : w%3=1) (hp : w.Prime) (hq : (2*w-1).Prime) : w ∈ candidates :=
  mem_candidates_iff.mpr ⟨hl,hh,hm,hp,hq⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem candidates_nodup : candidates.Nodup := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem candidates_count : candidates.length = 505 := by decide +kernel

end Erdos1052PrimePairs

end

/-! ## Component `Erdos1052_MixedCandidates` -/

section

/-! Finite remaining mixed-prime candidates after the two linear-fiber budgets. -/
namespace Erdos1052MixedCandidates
open Erdos1052Certificate Erdos1052MixedOdd

def budgetAllows (w : ℕ) : Bool :=
  let b := oddBill w
  decide (44220 < b + 21000 ∧
    44220*(9*4160448)*(3*(w-1)) + 2*10^9*(9*4160448) <
      b*(9*4160448)*(3*(w-1)) + 1633*10^9*(3*(w-1)))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem of_strict_budget {w : ℕ} (hw : 15292 ≤ w)
    (hb : (4422/10^8:ℚ) < (oddBill w:ℚ)/scale +
      min (21/10^6) (1633/(9*4160448)-2/(3*((w:ℚ)-1)))) : budgetAllows w = true := by
  have wpos : (15292:ℚ) ≤ w := by exact_mod_cast hw
  have hd : 0 < 3*((w:ℚ)-1) := by linarith
  let b := oddBill w
  have ha := lt_of_lt_of_le hb (add_le_add_right (min_le_left _ _) _)
  have hc := lt_of_lt_of_le hb (add_le_add_right (min_le_right _ _) _)
  change (4422/10^8:ℚ) < (b:ℚ)/scale + 21/10^6 at ha
  change (4422/10^8:ℚ) < (b:ℚ)/scale + (1633/(9*4160448) - 2/(3*((w:ℚ)-1))) at hc
  have h1 : (44220:ℚ)<(b:ℚ)+21000 := by norm_num [scale] at ha; linarith only [ha]
  have wt : ((w-1:ℕ):ℚ) = (w:ℚ)-1 := by exact_mod_cast Nat.cast_sub (R:=ℚ) (show 1≤w by omega)
  have h2 : (44220:ℚ)*(9*4160448)*(3*((w-1:ℕ):ℚ)) + 2*10^9*(9*4160448) <
      (b:ℚ)*(9*4160448)*(3*((w-1:ℕ):ℚ)) + 1633*10^9*(3*((w-1:ℕ):ℚ)) := by
    rw [wt]
    have ee : 2 / (3 * ((w:ℚ)-1)) < (b:ℚ)/scale + 1633/(9*4160448) - 4422/10^8 := by
      linarith only [hc]
    have vv := (div_lt_iff₀ hd).mp ee
    norm_num [scale] at vv
    linarith only [vv]
  simp only [budgetAllows,decide_eq_true_eq]
  change 44220 < b + 21000 ∧ _
  exact ⟨by exact_mod_cast h1,by exact_mod_cast h2⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def block0 : List ℕ := [15319,15331,15349,15391,15427,15541,15619,15661,15667,15679,15739,15787,15937,15991,16087,16189,16249,16267,16417,16519]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem check0 : block0.filter budgetAllows = [15319,15349,15391,15619,15661,15991,16249,16519] := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def block1 : List ℕ := [16651,16729,16747,16879,16981,17029,17107,17137,17191,17257,17449,17491,17659,17761,17839,17989,18049,18121,18217,18229]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem check1 : block1.filter budgetAllows = [16651,16729,17029,17449,17491,17659,17761,17839,18121] := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def block2 : List ℕ := [18397,18439,18451,18457,18637,18661,18679,18787,18859,18979,19141,19231,19417,19477,19489,19609,19687,19699,19867,20047]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem check2 : block2.filter budgetAllows = [18439,18451,18661,18679,18859,18979,19141,19489,19609] := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def block3 : List ℕ := [20089,20107,20347,20407,20509,20611,20641,20707,20809,20947,21031,21169,21187,21397,21481,21559,21589,21601,21661,21787]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem check3 : block3.filter budgetAllows = [20089,20611,20641,20809,21031,21169,21589,21601,21661] := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def block4 : List ℕ := [21799,21817,21859,22027,22051,22111,22129,22147,22447,22531,22669,22717,22741,22777,22807,22921,23011,23071,23131,23431]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem check4 : block4.filter budgetAllows = [21859,22051,22111,22129,22531,22741,23011,23071] := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def block5 : List ℕ := [23497,23509,23581,23677,23761,23767,23827,23857,23869,23899,23929,24061,24097,24169,24337,24379,24391,24517,24631,24697]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem check5 : block5.filter budgetAllows = [23509,23581,23761,23899,23929,24061,24169,24391,24631] := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def block6 : List ℕ := [24709,24799,24841,24979,25111,25171,25189,25411,25447,25579,25609,25621,25741,25759,25819,26029,26041,26119,26161,26227]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem check6 : block6.filter budgetAllows = [24799,24841,24979,25189,25411,25579,25609,25621,25741,25819,26029,26041,26119,26161] := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def block7 : List ℕ := [26251,26407,26431,26479,26539,26557,26641,26701,26959,27061,27067,27091,27109,27211,27259,27271,27337,27361,27487,27529]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem check7 : block7.filter budgetAllows = [26431,26479,26539,26701,27211,27259,27361,27529] := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def block8 : List ℕ := [27691,27751,27817,27919,27961,27967,28027,28051,28057,28099,28201,28219,28351,28387,28411,28429,28447,28537,28549,28597]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem check8 : block8.filter budgetAllows = [27751,27961,28051,28099,28219,28351,28549] := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def block9 : List ℕ := [28621,28687,28729,28927,29077,29209,29221,29269,29287,29347,29527,29599,29611,29641,29671,29917,30109,30169,30187,30319]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem check9 : block9.filter budgetAllows = [28621,28729,29209,29221,29611,29641,29671,30109,30319] := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def block10 : List ℕ := [30367,30469,30529,30577,30631,30649,30781,30829,30841,30859,30931,31069,31237,31249,31267,31327,31387,31657,31699,31771]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem check10 : block10.filter budgetAllows = [30529,30649,30781,30829,30859,31069,31699,31771] := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def block11 : List ℕ := [31849,31891,31957,32077,32119,32191,32257,32359,32587,32647,32707,32719,32749,32779,32839,32941,33151,33181,33301,33349]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem check11 : block11.filter budgetAllows = [31891,32119,32191,32359,32719,32749,32779,32839,33181,33301] := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def block12 : List ℕ := [33427,33487,33529,33577,33637,33739,33769,33871,33889,33967,33997,34057,34141,34261,34369,34501,34537,34729,34747,34849]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem check12 : block12.filter budgetAllows = [33871,34261,34501] := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def block13 : List ℕ := [34939,35059,35089,35149,35251,35311,35461,35491,35617,35671,35677,35797,35911,36037,36241,36307,36451,36469,36571,36709]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem check13 : block13.filter budgetAllows = [34939,35149,35311,35911,36241,36571] := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def block14 : List ℕ := [36739,36781,36847,37039,37159,37189,37357,37507,37567,37591,37861,37897,37957,38167,38281,38299,38377,38569,38821,39079]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem check14 : block14.filter budgetAllows = [37591,37861,38281] := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def block15 : List ℕ := [39097,39139,39439,39451,39667,39679,39769,39829,39847,39901,39937,40039,40087,40111,40237,40351,40357,40459,40507,40591]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem check15 : block15.filter budgetAllows = [39679,40351,40591] := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def block16 : List ℕ := [40759,40819,40927,41011,41077,41131,41281,41491,41539,41611,41617,41719,41809,41851,41887,42061,42157,42337,42349,42397]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem check16 : block16.filter budgetAllows = [41491] := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def block17 : List ℕ := [42457,42649,42667,42727,42859,42967,43177,43207,43591,43627,43669,43711,43717,43759,43777,43987,44059,44089,44119,44131]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem check17 : block17.filter budgetAllows = [44089] := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def block18 : List ℕ := [44257,44371,44449,44497,44647,44917,44959,45061,45541,45691,45697,45757,45979,46021,46279,46381,46411,46447,46471,46549]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem check18 : block18.filter budgetAllows = [] := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def block19 : List ℕ := [46567,46747,46819,46957,47017,47059,47137,47161,47221,47287,47389,47419,47497,47629,47659,47701,47791,47809,47857,47869]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem check19 : block19.filter budgetAllows = [] := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def block20 : List ℕ := [48049,48079,48091,48247,48259,48487,48541,48589,48751,48781,48889,48907,49009,49369,49477,49639,49789,49831,49939,50077]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem check20 : block20.filter budgetAllows = [] := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def block21 : List ℕ := [50119,50311,50581,50587,50599,50647,50671,50767,50821,50989,51001,51031,51061,51109,51151,51169,51199,51217,51241,51421]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem check21 : block21.filter budgetAllows = [] := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def block22 : List ℕ := [51439,51679,51787,51829,51907,51991,52027,52057,52081,52237,52387,52627,52639,52807,52837,52957,52999,53017,53149,53161]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem check22 : block22.filter budgetAllows = [] := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def block23 : List ℕ := [53269,53377,53401,53479,53527,53551,53569,53791,53857,53881,53887,54151,54277,54319,54601,54679,54721,54727,54799,54949]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem check23 : block23.filter budgetAllows = [] := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def block24 : List ℕ := [55009,55117,55219,55291,55411,55441,55609,55819,55849,55987,56131,56149,56311,56509,56671,56779,57037,57097,57139,57301]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem check24 : block24.filter budgetAllows = [] := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def block25 : List ℕ := [57331,57457,57487,57529,57559]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem check25 : block25.filter budgetAllows = [] := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
def starting : List ℕ := [15319,15331,15349,15391,15427,15541,15619,15661,15667,15679,15739,15787,15937,15991,16087,16189,16249,16267,16417,16519,16651,16729,16747,16879,16981,17029,17107,17137,17191,17257,17449,17491,17659,17761,17839,17989,18049,18121,18217,18229,18397,18439,18451,18457,18637,18661,18679,18787,18859,18979,19141,19231,19417,19477,19489,19609,19687,19699,19867,20047,20089,20107,20347,20407,20509,20611,20641,20707,20809,20947,21031,21169,21187,21397,21481,21559,21589,21601,21661,21787,21799,21817,21859,22027,22051,22111,22129,22147,22447,22531,22669,22717,22741,22777,22807,22921,23011,23071,23131,23431,23497,23509,23581,23677,23761,23767,23827,23857,23869,23899,23929,24061,24097,24169,24337,24379,24391,24517,24631,24697,24709,24799,24841,24979,25111,25171,25189,25411,25447,25579,25609,25621,25741,25759,25819,26029,26041,26119,26161,26227,26251,26407,26431,26479,26539,26557,26641,26701,26959,27061,27067,27091,27109,27211,27259,27271,27337,27361,27487,27529,27691,27751,27817,27919,27961,27967,28027,28051,28057,28099,28201,28219,28351,28387,28411,28429,28447,28537,28549,28597,28621,28687,28729,28927,29077,29209,29221,29269,29287,29347,29527,29599,29611,29641,29671,29917,30109,30169,30187,30319,30367,30469,30529,30577,30631,30649,30781,30829,30841,30859,30931,31069,31237,31249,31267,31327,31387,31657,31699,31771,31849,31891,31957,32077,32119,32191,32257,32359,32587,32647,32707,32719,32749,32779,32839,32941,33151,33181,33301,33349,33427,33487,33529,33577,33637,33739,33769,33871,33889,33967,33997,34057,34141,34261,34369,34501,34537,34729,34747,34849,34939,35059,35089,35149,35251,35311,35461,35491,35617,35671,35677,35797,35911,36037,36241,36307,36451,36469,36571,36709,36739,36781,36847,37039,37159,37189,37357,37507,37567,37591,37861,37897,37957,38167,38281,38299,38377,38569,38821,39079,39097,39139,39439,39451,39667,39679,39769,39829,39847,39901,39937,40039,40087,40111,40237,40351,40357,40459,40507,40591,40759,40819,40927,41011,41077,41131,41281,41491,41539,41611,41617,41719,41809,41851,41887,42061,42157,42337,42349,42397,42457,42649,42667,42727,42859,42967,43177,43207,43591,43627,43669,43711,43717,43759,43777,43987,44059,44089,44119,44131,44257,44371,44449,44497,44647,44917,44959,45061,45541,45691,45697,45757,45979,46021,46279,46381,46411,46447,46471,46549,46567,46747,46819,46957,47017,47059,47137,47161,47221,47287,47389,47419,47497,47629,47659,47701,47791,47809,47857,47869,48049,48079,48091,48247,48259,48487,48541,48589,48751,48781,48889,48907,49009,49369,49477,49639,49789,49831,49939,50077,50119,50311,50581,50587,50599,50647,50671,50767,50821,50989,51001,51031,51061,51109,51151,51169,51199,51217,51241,51421,51439,51679,51787,51829,51907,51991,52027,52057,52081,52237,52387,52627,52639,52807,52837,52957,52999,53017,53149,53161,53269,53377,53401,53479,53527,53551,53569,53791,53857,53881,53887,54151,54277,54319,54601,54679,54721,54727,54799,54949,55009,55117,55219,55291,55411,55441,55609,55819,55849,55987,56131,56149,56311,56509,56671,56779,57037,57097,57139,57301,57331,57457,57487,57529,57559]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
def survivors : List ℕ := [15319,15349,15391,15619,15661,15991,16249,16519,16651,16729,17029,17449,17491,17659,17761,17839,18121,18439,18451,18661,18679,18859,18979,19141,19489,19609,20089,20611,20641,20809,21031,21169,21589,21601,21661,21859,22051,22111,22129,22531,22741,23011,23071,23509,23581,23761,23899,23929,24061,24169,24391,24631,24799,24841,24979,25189,25411,25579,25609,25621,25741,25819,26029,26041,26119,26161,26431,26479,26539,26701,27211,27259,27361,27529,27751,27961,28051,28099,28219,28351,28549,28621,28729,29209,29221,29611,29641,29671,30109,30319,30529,30649,30781,30829,30859,31069,31699,31771,31891,32119,32191,32359,32719,32749,32779,32839,33181,33301,33871,34261,34501,34939,35149,35311,35911,36241,36571,37591,37861,38281,39679,40351,40591,41491,44089]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem full : starting.filter budgetAllows = survivors := by
  have decomp : starting = block0 ++ block1 ++ block2 ++ block3 ++ block4 ++ block5 ++ block6 ++ block7 ++ block8 ++ block9 ++ block10 ++ block11 ++ block12 ++ block13 ++ block14 ++ block15 ++ block16 ++ block17 ++ block18 ++ block19 ++ block20 ++ block21 ++ block22 ++ block23 ++ block24 ++ block25 := rfl
  rw [decomp]
  simp only [List.filter_append,check0,check1,check2,check3,check4,check5,check6,check7,check8,check9,check10,check11,check12,check13,check14,check15,check16,check17,check18,check19,check20,check21,check22,check23,check24,check25]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem survivor_of_budget {w : ℕ} (hw : 15292 ≤ w) (hprior : w ∈ starting)
    (hb : (4422/10^8:ℚ) < (oddBill w:ℚ)/scale +
      min (21/10^6) (1633/(9*4160448)-2/(3*((w:ℚ)-1)))) : w ∈ survivors := by
  rw [← full]
  exact List.mem_filter.mpr ⟨hprior,of_strict_budget hw hb⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem survivors_size : survivors.length = 125 := by decide +kernel

end Erdos1052MixedCandidates

end

/-! ## Component `FiniteClassification` -/

section

namespace Erdos1052H2Finite
open Erdos1052H2Supply Erdos1052H2Supply.Support Erdos1052H2Two Erdos1052H2Mixed
open Erdos1052MixedCandidates

def FiniteSurvivor (n : ℕ) (S : Finset ℕ) : Prop :=
  S.card = 3 ∧ ¬ 19867 ∣ n ∧
  ∃ z w, w ∈ survivors ∧ S = {3967,w,z} ∧
    z.Prime ∧ w.Prime ∧ 15292 ≤ z ∧ 15292 ≤ w ∧ z ≠ w ∧ z%3 = 2 ∧ w%3 = 1 ∧
    z ∣ 2^(padicValNat 2 n)+1 ∧ Even (n.factorization z) ∧ 2*w-1 ∈ simple n

theorem classified {n : ℕ} {S : Finset ℕ}
    (perf : ByUnitaryProduct n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hadm : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hcap : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n)
    (h31 : 31 ∣ n) (h223 : 223 ∣ n) (h607 : 607 ∣ n)
    (hN : ∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z))
    (h16 : 16 ∣ padicValNat 2 n) (h64 : padicValNat 2 n % 64 ≠ 32)
    (hsmall : ∀ q : ℕ, q.Prime → q ∣ n → q < 152 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31)
    (h991 : ¬ 991 ∣ n) (hx : 3967 ∈ S)
    (hlo : 2 ≤ S.card) (hhi : S.card ≤ 4)
    (hgap : ∀ z ∈ S, z ≠ 3967 → 7756 ≤ z ∧
      (3 ≤ S.card → 15292 ≤ z) ∧ (4 ≤ S.card → 50003 ≤ z))
    (h31source : ∀ q ∈ n.primeFactors, q ≠ 3967 → ¬ 31 ∣ 1 + q ^ n.factorization q) : FiniteSurvivor n S := by
  obtain ⟨hc,hno,z,w,he,zp,wp,hz,hw,ne,zm,wm,seed,evenz,linear⟩ :=
    mixed_survivor perf hS hadm hcap h3 h5 h7 h19 h31 h223 h607 hN h16 h64
      hsmall h991 hx hlo hhi hgap h31source
  have gap := fun p hp hn => (hgap p hp hn).1
  have seven' := seven_mem perf.2.ne' hS gap h3 h5 h7 h19 h31 h223 h607
  have G := simple_graph_of_h2 perf hS seven' hx gap h31source
  have hb := (by decide : 32≤48).trans (binary_at_least_48 perf seven' h16 h64)
  have upper := mixed_w_lt perf hS G he hz hw ne zm wm h16 hb seed
  have cost := necessary_table_cost perf hS G he hz hw ne zm wm h16 hb seed hcap
  have hPair := Erdos1052PrimePairs.candidates_complete hw upper wm wp
    (Nat.prime_of_mem_primeFactors (mem_simple linear).1)
  have hIn := survivor_of_budget hw (show w ∈ starting from hPair) cost
  exact ⟨hc,hno,z,w,hIn,he,zp,wp,hz,hw,ne,zm,wm,seed,evenz,linear⟩

end Erdos1052H2Finite

end

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H1_R1_H2_R1.H1 := by
  intro n hn S hS hadm hcap h3 h5 h7 h19 h31 h223 h607 hN h16 h64 hsmall h991 hx hl hu hgap h31source
  have perf : Erdos1052H2Supply.ByUnitaryProduct n :=
    ⟨OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn, hn.2⟩
  obtain ⟨hc, hno, z, w, hw, he, hzp, hwp, hzlo, hwlo, hne, hzm, hwm, hseed, hpar, hsimple⟩ :=
    Erdos1052H2Finite.classified perf hS hadm hcap h3 h5 h7 h19 h31 h223 h607 hN h16 h64
      hsmall h991 hx hl hu hgap h31source
  obtain ⟨hmem, _, hexp⟩ := Erdos1052H2Supply.Support.mem_simple hsimple
  exact ⟨hc, hno, z, w, hw, he, hzp, hwp, hzlo, hwlo, hne, hzm, hwm, hseed, hpar,
    Nat.prime_of_mem_primeFactors hmem, hexp⟩
