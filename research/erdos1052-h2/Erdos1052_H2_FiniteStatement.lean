import Erdos1052_H2_Finite
import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
Independent check of the source statement of PR #55857. The two original
definitions are from Formal Conjectures, Copyright 2025 The Formal Conjectures
Authors (Apache 2.0). The proof of the unitary product formula below is from
the upstream first reduction, credited to Adam Carter (@adammcarter).
The H2 definition is verbatim from PR #55857 by @ogawa-tdu, Git blob
35cceafd0ef87c0661d046d7bfcba111d52ee0d6.
-/

namespace Erdos1052
/-- A proper unitary divisor of $n$ is a divisor $d$ of $n$
such that $d$ is coprime to $n/d$, and $d < n$. -/
def properUnitaryDivisors (n : ℕ) : Finset ℕ :=
  {d ∈ Finset.Ico 1 n | d ∣ n ∧ d.Coprime (n / d)}

/-- A number $n > 0$ is a unitary perfect number if it is the sum of its proper unitary divisors. -/
def IsUnitaryPerfect (n : ℕ) : Prop :=
  ∑ i ∈ properUnitaryDivisors n, i = n ∧ 0 < n
end Erdos1052

namespace OMA.R_Erdos1052_erdos_1052_R1
theorem mem_udiv {n d : ℕ} :
    d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors ↔ d ∣ n ∧ n ≠ 0 ∧ d.Coprime (n / d) := by
  simp [and_assoc]

theorem self_mem_udiv {n : ℕ} (hn : n ≠ 0) :
    n ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  rw [mem_udiv, Nat.div_self (Nat.pos_of_ne_zero hn)]
  exact ⟨dvd_rfl, hn, Nat.coprime_one_right n⟩

theorem proper_eq_erase (n : ℕ) :
    Erdos1052.properUnitaryDivisors n = (Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors).erase n := by
  ext d
  simp only [Erdos1052.properUnitaryDivisors, Finset.mem_filter, Finset.mem_Ico, Finset.mem_erase,
    Nat.mem_divisors]
  constructor
  · rintro ⟨⟨h1, h2⟩, hd, hc⟩
    exact ⟨h2.ne, ⟨hd, by omega⟩, hc⟩
  · rintro ⟨hne, ⟨hd, hn⟩, hc⟩
    have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
    exact ⟨⟨Nat.pos_of_ne_zero hd0,
      lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) hne⟩, hd, hc⟩

theorem sum_udiv_eq_sum_proper_add {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d =
      (∑ i ∈ Erdos1052.properUnitaryDivisors n, i) + n := by
  rw [proper_eq_erase, Finset.sum_erase_add _ _ (self_mem_udiv hn)]

-- A unitary perfect number is positive and its unitary divisor sum equals 2 * n.
theorem sum_udiv_of_isUnitaryPerfect {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    0 < n ∧ ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d = 2 * n := by
  obtain ⟨hs, hpos⟩ := h
  refine ⟨hpos, ?_⟩
  rw [sum_udiv_eq_sum_proper_add hpos.ne', hs]
  ring

theorem factorization_of_mem_udiv {n d : ℕ}
    (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) (p : ℕ) :
    d.factorization p = if p ∈ d.primeFactors then n.factorization p else 0 := by
  obtain ⟨hd, hn, hc⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hq : n / d ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) (Nat.pos_of_ne_zero hd0)).ne'
  have hmul : n = d * (n / d) := (Nat.mul_div_cancel' hd).symm
  split_ifs with hp
  · have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hnd : ¬ p ∣ n / d := by
      intro h'
      have := Nat.dvd_gcd hpd h'
      rw [hc.gcd_eq_one] at this
      exact hpp.not_dvd_one this
    conv_rhs => rw [hmul]
    rw [Nat.factorization_mul hd0 hq, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]
  · by_contra h'
    exact hp (Nat.support_factorization d ▸ Finsupp.mem_support_iff.mpr h')

theorem ppart_ne_zero {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    ∏ p ∈ S, p ^ n.factorization p ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero

theorem factorization_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) (q : ℕ) :
    (∏ p ∈ S, p ^ n.factorization p).factorization q = if q ∈ S then n.factorization q else 0 := by
  rw [Nat.factorization_prod (fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero), Finsupp.finsetSum_apply]
  rw [Finset.sum_congr rfl (fun p hp => by
    rw [(Nat.prime_of_mem_primeFactors (hS hp)).factorization_pow, Finsupp.single_apply])]
  exact Finset.sum_ite_eq' S q _

theorem primeFactors_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p).primeFactors = S := by
  ext q
  rw [← Nat.support_factorization, Finsupp.mem_support_iff, factorization_ppart hS]
  split_ifs with h
  · simp only [h, iff_true]
    exact Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hS h)
  · simp [h]

theorem ppart_mem_udiv {n : ℕ} (hn : n ≠ 0) {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p) ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  have h0 := ppart_ne_zero hS
  have hdvd : (∏ p ∈ S, p ^ n.factorization p) ∣ n := by
    rw [← Nat.factorization_le_iff_dvd h0 hn]
    intro q
    rw [factorization_ppart hS]
    split_ifs <;> simp
  refine mem_udiv.mpr ⟨hdvd, hn, Nat.coprime_of_dvd fun p hp h1 h2 => ?_⟩
  have hq : n / (∏ p ∈ S, p ^ n.factorization p) ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd) (Nat.pos_of_ne_zero h0)).ne'
  have e1 := (hp.dvd_iff_one_le_factorization h0).mp h1
  have e2 := (hp.dvd_iff_one_le_factorization hq).mp h2
  rw [factorization_ppart hS] at e1
  rw [Nat.factorization_div hdvd, Finsupp.tsub_apply, factorization_ppart hS] at e2
  split_ifs at e1 e2 <;> omega

theorem eq_ppart_of_mem_udiv {n d : ℕ}
    (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) :
    d = ∏ p ∈ d.primeFactors, p ^ n.factorization p := by
  obtain ⟨hd, hn, -⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hsub := Nat.primeFactors_mono hd hn
  exact Nat.eq_of_factorization_eq hd0 (ppart_ne_zero hsub) fun q => by
    rw [factorization_of_mem_udiv h, factorization_ppart hsub]

-- Product formula: the unitary divisor sum of n is the product of (1 + p^a) over p^a || n.
theorem sum_udiv_eq_prod {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d =
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  rw [Finset.prod_one_add]
  exact Finset.sum_nbij' (fun d => d.primeFactors) (fun S => ∏ p ∈ S, p ^ n.factorization p)
    (fun d hd => Finset.mem_powerset.mpr (Nat.primeFactors_mono (mem_udiv.mp hd).1 hn))
    (fun S hS => ppart_mem_udiv hn (Finset.mem_powerset.mp hS))
    (fun d hd => (eq_ppart_of_mem_udiv hd).symm)
    (fun S hS => primeFactors_ppart (Finset.mem_powerset.mp hS))
    (fun d hd => eq_ppart_of_mem_udiv hd)

theorem prod_eq_two_mul {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  obtain ⟨hpos, hs⟩ := sum_udiv_of_isUnitaryPerfect h
  rw [← sum_udiv_eq_prod hpos.ne']
  exact hs


end OMA.R_Erdos1052_erdos_1052_R1

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H1_R1
def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    607 ∣ n → 223 ∣ n → ¬ 433 ∣ n → ¬ 991 ∣ n → ¬ 1213 ∣ n → ¬ 1783 ∣ n →
    3967 ∣ n →
    Odd (n.factorization 3967) →
    ¬ 31 ∣ n.factorization 3967 →
    (∀ d ∈ ({5,11,13,23,29,41,53} : Finset ℕ), ¬ d ∣ n.factorization 3967) →
    (∀ q ∈ n.primeFactors, q ≠ 3967 → ¬ 31 ∣ 1 + q ^ n.factorization q) →
    3 ≤ n.factorization 3967 → 3967 ∈ S →
    2 ≤ S.card → S.card ≤ 4 →
    (∀ z ∈ S, z ≠ 3967 → 7756 ≤ z ∧
      (3 ≤ S.card → 15292 ≤ z) ∧ (4 ≤ S.card → 50003 ≤ z)) →
    (∀ d ∈ ({17,47,137,173,193,233,281,443,491} : Finset ℕ), ¬ d ∣ n.factorization 3967) →
    padicValNat 2 n ≤ A
end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H1_R1

namespace Erdos1052H2Result

def AbsentCase : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    607 ∣ n → 223 ∣ n → ¬ 433 ∣ n → ¬ 991 ∣ n → ¬ 1213 ∣ n → ¬ 1783 ∣ n →
    3967 ∣ n →
    Odd (n.factorization 3967) →
    ¬ 31 ∣ n.factorization 3967 →
    (∀ d ∈ ({5,11,13,23,29,41,53} : Finset ℕ), ¬ d ∣ n.factorization 3967) →
    (∀ q ∈ n.primeFactors, q ≠ 3967 → ¬ 31 ∣ 1 + q ^ n.factorization q) →
    3 ≤ n.factorization 3967 → 3967 ∈ S →
    2 ≤ S.card → S.card ≤ 4 →
    (∀ z ∈ S, z ≠ 3967 → 7756 ≤ z ∧
      (3 ≤ S.card → 15292 ≤ z) ∧ (4 ≤ S.card → 50003 ≤ z)) →
    (∀ d ∈ ({17,47,137,173,193,233,281,443,491} : Finset ℕ), ¬ d ∣ n.factorization 3967) →
    (¬ 19867 ∣ n) → padicValNat 2 n ≤ A

theorem h2_iff_19867_absent : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H1_R1.H2 ↔ AbsentCase := by
  constructor
  · rintro ⟨A,hA⟩
    refine ⟨A,?_⟩
    intro n hn hns S hS hadm hcap h4 h3 h5 h7 h19 hN h16 h64 h31 hsmall h607 h223
      h433 h991 h1213 h1783 h3967 ho h31e hexc h31source h3e hx hl hu hgap hnew _
    exact hA n hn hns S hS hadm hcap h4 h3 h5 h7 h19 hN h16 h64 h31 hsmall h607 h223
      h433 h991 h1213 h1783 h3967 ho h31e hexc h31source h3e hx hl hu hgap hnew
  · rintro ⟨A,hA⟩
    refine ⟨A,?_⟩
    intro n hn hns S hS hadm hcap h4 h3 h5 h7 h19 hN h16 h64 h31 hsmall h607 h223
      h433 h991 h1213 h1783 h3967 ho h31e hexc h31source h3e hx hl hu hgap hnew
    have perf : Erdos1052H2Supply.ByUnitaryProduct n :=
      ⟨OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn,hn.2⟩
    have h := Erdos1052H2Supply.Support.not_dvd_19867_of_h2 perf hS hadm hcap
      h3 h5 h7 h19 h31 h223 h607 hN h16 h64 hsmall h991 hx hgap h31source
    exact hA n hn hns S hS hadm hcap h4 h3 h5 h7 h19 hN h16 h64 h31 hsmall h607 h223
      h433 h991 h1213 h1783 h3967 ho h31e hexc h31source h3e hx hl hu hgap hnew h

end Erdos1052H2Result
#print axioms Erdos1052H2Result.h2_iff_19867_absent


set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

namespace Erdos1052H2Finite
open Erdos1052MixedCandidates

def AtPrime (w A : ℕ) : Prop := ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    607 ∣ n → 223 ∣ n → ¬ 433 ∣ n → ¬ 991 ∣ n → ¬ 1213 ∣ n → ¬ 1783 ∣ n →
    3967 ∣ n →
    Odd (n.factorization 3967) →
    ¬ 31 ∣ n.factorization 3967 →
    (∀ d ∈ ({5,11,13,23,29,41,53} : Finset ℕ), ¬ d ∣ n.factorization 3967) →
    (∀ q ∈ n.primeFactors, q ≠ 3967 → ¬ 31 ∣ 1 + q ^ n.factorization q) →
    3 ≤ n.factorization 3967 → 3967 ∈ S →
    2 ≤ S.card → S.card ≤ 4 →
    (∀ z ∈ S, z ≠ 3967 → 7756 ≤ z ∧
      (3 ≤ S.card → 15292 ≤ z) ∧ (4 ≤ S.card → 50003 ≤ z)) →
    (∀ d ∈ ({17,47,137,173,193,233,281,443,491} : Finset ℕ), ¬ d ∣ n.factorization 3967) →
    w ∈ S → padicValNat 2 n ≤ A

theorem survivor_set_size : survivors.toFinset.card = 125 := by decide +kernel
theorem survivor_range : ∀ w ∈ survivors, 15319 ≤ w ∧ w ≤ 44089 := by decide +kernel
theorem range_attained : 15319 ∈ survivors ∧ 44089 ∈ survivors := by decide +kernel

/-- The finitely many individual bounds may depend on w. The reverse implication
uses their maximum, giving the single uniform bound of the upstream statement. -/
theorem h2_iff_finitely_many_bounds :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H1_R1.H2 ↔
      ∀ w ∈ survivors, ∃ A : ℕ, AtPrime w A := by
  classical
  constructor
  · rintro ⟨A,hA⟩ w _hw
    refine ⟨A,?_⟩
    intro n hn hns S hS hadm hcap h4 h3 h5 h7 h19 hN h16 h64 h31 hsmall h607 h223
      h433 h991 h1213 h1783 h3967 ho h31e hexc h31source h3e hx hl hu hgap hnew _hwS
    exact hA n hn hns S hS hadm hcap h4 h3 h5 h7 h19 hN h16 h64 h31 hsmall h607 h223
      h433 h991 h1213 h1783 h3967 ho h31e hexc h31source h3e hx hl hu hgap hnew
  · intro h
    let b : ℕ → ℕ := fun w => if hw : w ∈ survivors then (h w hw).choose else 0
    have hb (w : ℕ) (hw : w ∈ survivors) : AtPrime w (b w) := by
      simp only [b, dif_pos hw]
      exact (h w hw).choose_spec
    refine ⟨survivors.toFinset.sup b,?_⟩
    intro n hn hns S hS hadm hcap h4 h3 h5 h7 h19 hN h16 h64 h31 hsmall h607 h223
      h433 h991 h1213 h1783 h3967 ho h31e hexc h31source h3e hx hl hu hgap hnew
    have perf : Erdos1052H2Supply.ByUnitaryProduct n :=
      ⟨OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn,hn.2⟩
    obtain ⟨_,_,z,w,hW,hSet,_⟩ := classified perf hS hadm hcap h3 h5 h7 h19 h31 h223 h607
      hN h16 h64 hsmall h991 hx hl hu hgap h31source
    have hwS : w ∈ S := by simp [hSet]
    exact (hb w hW n hn hns S hS hadm hcap h4 h3 h5 h7 h19 hN h16 h64 h31 hsmall h607 h223
      h433 h991 h1213 h1783 h3967 ho h31e hexc h31source h3e hx hl hu hgap hnew hwS).trans
        (Finset.le_sup (f := b) (List.mem_toFinset.mpr hW))

end Erdos1052H2Finite
#print axioms Erdos1052H2Finite.h2_iff_finitely_many_bounds
#print axioms Erdos1052H2Finite.survivor_set_size
