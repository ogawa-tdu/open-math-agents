import Erdos1052_H2_FiniteStatement
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Order.Field
/-! Standalone version. The following bounded-support lemmas are those from the upstream first
reduction by Adam Carter, whose finiteness argument implements Subbarao and Warren. -/
namespace OMA.R_Erdos1052_erdos_1052_R1
theorem prod_primeFactors_pow_self {n : ℕ} (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n :=
  (eq_ppart_of_mem_udiv (self_mem_udiv hn)).symm

-- For every k and every real r there are only finitely many k-element sets T of positive
-- naturals with prod over q in T of (1 + 1/q) equal to r.
theorem finite_finsets_prod_one_add_inv (k : ℕ) : ∀ r : ℝ,
    {T : Finset ℕ | T.card = k ∧ (∀ q ∈ T, 0 < q) ∧ ∏ q ∈ T, (1 + (q : ℝ)⁻¹) = r}.Finite := by
  induction k with
  | zero =>
    intro r
    refine (Set.finite_singleton (∅ : Finset ℕ)).subset ?_
    rintro T ⟨hT, -, -⟩
    exact Set.mem_singleton_iff.mpr (Finset.card_eq_zero.mp hT)
  | succ k ih =>
    intro r
    by_cases hr : 1 < r
    · have hlim : Filter.Tendsto (fun m : ℕ => ((1 : ℝ) + (m : ℝ)⁻¹) ^ (k + 1))
          Filter.atTop (nhds 1) := by
        have := (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))
        simpa using this.pow (k + 1)
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hlim.eventually (gt_mem_nhds hr))
      refine (Set.Finite.biUnion (Set.finite_lt_nat N) fun m _ =>
        (ih (r / (1 + (m : ℝ)⁻¹))).image (insert m)).subset ?_
      rintro T ⟨hcard, hpos, hprod⟩
      have hne : T.Nonempty := Finset.card_pos.mp (by omega)
      set m := T.min' hne with hm
      have hmT : m ∈ T := Finset.min'_mem T hne
      have hm0 : (0 : ℝ) < m := by exact_mod_cast hpos m hmT
      have hfac : (0 : ℝ) < 1 + (m : ℝ)⁻¹ := by positivity
      have hsplit := Finset.mul_prod_erase T (fun q : ℕ => (1 + (q : ℝ)⁻¹)) hmT
      simp only [Set.mem_iUnion, Set.mem_image, Set.mem_ofPred_eq]
      refine ⟨m, ?_, T.erase m, ⟨?_, ?_, ?_⟩, Finset.insert_erase hmT⟩
      · by_contra hlt
        have hle : r ≤ (1 + (m : ℝ)⁻¹) ^ (k + 1) := by
          rw [← hprod, ← hcard, ← Finset.prod_const]
          refine Finset.prod_le_prod (fun q hq => by positivity) (fun q hq => ?_)
          have hq0 : (0 : ℝ) < q := by exact_mod_cast hpos q hq
          have : (m : ℝ) ≤ q := by exact_mod_cast Finset.min'_le T q hq
          linarith [inv_anti₀ hm0 this]
        exact absurd (hN m (by omega)) (not_lt.mpr hle)
      · rw [Finset.card_erase_of_mem hmT, hcard]; rfl
      · exact fun q hq => hpos q (Finset.mem_of_mem_erase hq)
      · rw [eq_div_iff hfac.ne', mul_comm, hsplit, hprod]
    · refine Set.Finite.subset (Set.finite_empty) ?_
      rintro T ⟨hcard, hpos, hprod⟩
      exfalso
      have hne : T.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨m, hmT⟩ := hne
      have hm0 : (0 : ℝ) < m := by exact_mod_cast hpos m hmT
      have hsplit := Finset.mul_prod_erase T (fun q : ℕ => (1 + (q : ℝ)⁻¹)) hmT
      have h1 : 1 ≤ ∏ q ∈ T.erase m, (1 + (q : ℝ)⁻¹) :=
        Finset.one_le_prod fun q hq => by
          have : (0 : ℝ) ≤ (q : ℝ)⁻¹ := by positivity
          linarith
      have h2 : (0 : ℝ) < (m : ℝ)⁻¹ := by positivity
      have : 1 < (1 + (m : ℝ)⁻¹) * ∏ q ∈ T.erase m, (1 + (q : ℝ)⁻¹) := by nlinarith
      rw [hsplit, hprod] at this
      exact hr this

-- Subbarao-Warren 1966, Theorem 4: for each fixed k, only finitely many unitary perfect
-- numbers have exactly k distinct prime factors.
theorem finite_card_primeFactors (k : ℕ) :
    {n | Erdos1052.IsUnitaryPerfect n ∧ n.primeFactors.card = k}.Finite := by
  refine ((finite_finsets_prod_one_add_inv k 2).image (fun T => ∏ q ∈ T, q)).subset ?_
  rintro n ⟨h, hk⟩
  obtain ⟨hpos, hs⟩ := sum_udiv_of_isUnitaryPerfect h
  have hn0 : n ≠ 0 := hpos.ne'
  have hexp : ∀ p ∈ n.primeFactors, 0 < n.factorization p := fun p hp =>
    (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn0
      (Nat.dvd_of_mem_primeFactors hp)
  have hinj : Set.InjOn (fun p => p ^ n.factorization p) n.primeFactors := by
    intro p hp p' hp' heq
    have e1 := Nat.primeFactors_prime_pow (hexp p hp).ne' (Nat.prime_of_mem_primeFactors hp)
    have e2 := Nat.primeFactors_prime_pow (hexp p' hp').ne' (Nat.prime_of_mem_primeFactors hp')
    simp only at heq
    rw [heq, e2] at e1
    exact (Finset.singleton_inj.mp e1).symm
  have hself : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := prod_primeFactors_pow_self hn0
  have hR : ∏ p ∈ n.primeFactors, ((p : ℝ) ^ n.factorization p) = n := by exact_mod_cast hself
  have hS : ∏ p ∈ n.primeFactors, ((1 : ℝ) + (p : ℝ) ^ n.factorization p) = 2 * n := by
    rw [sum_udiv_eq_prod hn0] at hs
    exact_mod_cast hs
  have hn0' : (n : ℝ) ≠ 0 := by exact_mod_cast hn0
  refine ⟨n.primeFactors.image (fun p => p ^ n.factorization p), ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [Finset.card_image_of_injOn hinj, hk]
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    exact pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  · rw [Finset.prod_image hinj]
    have : ∀ p ∈ n.primeFactors, (1 + (((p ^ n.factorization p : ℕ)) : ℝ)⁻¹) =
        ((1 : ℝ) + (p : ℝ) ^ n.factorization p) / ((p : ℝ) ^ n.factorization p) := by
      intro p hp
      have : (0 : ℝ) < (p : ℝ) ^ n.factorization p := by
        have := (Nat.prime_of_mem_primeFactors hp).pos
        positivity
      push_cast
      field_simp
      ring
    rw [Finset.prod_congr rfl this, Finset.prod_div_distrib, hS, hR]
    field_simp
  · show ∏ q ∈ n.primeFactors.image (fun p => p ^ n.factorization p), q = n
    rw [Finset.prod_image hinj, hself]


-- A unitary perfect n has at most v_2(n) + 1 odd prime factors.
theorem card_odd_primeFactors_le {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    (n.primeFactors.filter (fun p => p ≠ 2)).card ≤ padicValNat 2 n + 1 := by
  have hpos : 0 < n := h.2
  have h1 := prod_eq_two_mul h
  have hev : ∀ p ∈ n.primeFactors.filter (fun p => p ≠ 2), 2 ∣ 1 + p ^ n.factorization p := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
    have hpo : Odd p := (Nat.prime_of_mem_primeFactors hp1).odd_of_ne_two hp2
    rw [add_comm, ← even_iff_two_dvd]
    exact (hpo.pow).add_one
  have hdvd : 2 ^ (n.primeFactors.filter (fun p => p ≠ 2)).card ∣ 2 * n := by
    rw [← h1, ← Finset.prod_const]
    exact (Finset.prod_dvd_prod_of_dvd _ _ hev).trans
      (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _))
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hle := (padicValNat_dvd_iff_le (by omega : 2 * n ≠ 0)).mp hdvd
  rw [padicValNat.mul (by norm_num) hpos.ne', padicValNat_self] at hle
  omega

-- Subbarao-Warren 1966, from Lemma 1 (3.2): a unitary perfect n has at most v_2(n) + 2
-- distinct prime factors.
theorem card_primeFactors_le {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    n.primeFactors.card ≤ padicValNat 2 n + 2 := by
  have hT := card_odd_primeFactors_le h
  have hsub : n.primeFactors ⊆ insert 2 (n.primeFactors.filter (fun p => p ≠ 2)) := by
    intro p hp
    by_cases h2 : p = 2
    · simp [h2]
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hp, h2⟩)
  calc n.primeFactors.card
      ≤ (insert 2 (n.primeFactors.filter (fun p => p ≠ 2))).card := Finset.card_le_card hsub
    _ ≤ (n.primeFactors.filter (fun p => p ≠ 2)).card + 1 := Finset.card_insert_le _ _
    _ ≤ padicValNat 2 n + 2 := by omega


end OMA.R_Erdos1052_erdos_1052_R1
/-! Completion criteria for the exact H2 in PR 55857. This uses the upstream finiteness theorem for a fixed number of prime factors. -/
namespace Erdos1052H2Audit
open OMA.R_Erdos1052_erdos_1052_R1

/-- Positive integers satisfying all antecedents of H2 for some witness S. -/
def candidates : Set ℕ := { n |
  Erdos1052.IsUnitaryPerfect n ∧ ¬ Squarefree (n / 2 ^ padicValNat 2 n) ∧
  ∃ S : Finset ℕ,
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) ∧
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 ∧
    4 ∣ padicValNat 2 n ∧
    3 ∣ n ∧
    5 ∣ n ∧
    7 ∣ n ∧
    19 ∣ n ∧
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) ∧
    16 ∣ padicValNat 2 n ∧
    padicValNat 2 n % 64 ≠ 32 ∧
    31 ∣ n ∧
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) ∧
    607 ∣ n ∧
    223 ∣ n ∧
    ¬ 433 ∣ n ∧
    ¬ 991 ∣ n ∧
    ¬ 1213 ∣ n ∧
    ¬ 1783 ∣ n ∧
    3967 ∣ n ∧
    Odd (n.factorization 3967) ∧
    ¬ 31 ∣ n.factorization 3967 ∧
    (∀ d ∈ ({5,11,13,23,29,41,53} : Finset ℕ), ¬ d ∣ n.factorization 3967) ∧
    (∀ q ∈ n.primeFactors, q ≠ 3967 → ¬ 31 ∣ 1 + q ^ n.factorization q) ∧
    3 ≤ n.factorization 3967 ∧
    3967 ∈ S ∧
    2 ≤ S.card ∧
    S.card ≤ 4 ∧
    (∀ z ∈ S, z ≠ 3967 → 7756 ≤ z ∧
      (3 ≤ S.card → 15292 ≤ z) ∧ (4 ≤ S.card → 50003 ≤ z)) ∧
    (∀ d ∈ ({17,47,137,173,193,233,281,443,491} : Finset ℕ), ¬ d ∣ n.factorization 3967) }

theorem exact_family : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H1_R1.H2 ↔
    ∃ A : ℕ, ∀ n ∈ candidates, padicValNat 2 n ≤ A := by
  constructor
  · rintro ⟨A, bound⟩
    use A
    rintro n ⟨perfect, nonsq, S, support, admissible, cap, four, three, five, seven, nineteen, extend, sixteen, residue, thirtyone, small, p607, p223, no433, no991, no1213, no1783, p3967, odd, no31, excluded, unique31, e3, member, smin, smax, gap, more⟩
    exact bound n perfect nonsq S support admissible cap four three five seven nineteen extend sixteen residue thirtyone small p607 p223 no433 no991 no1213 no1783 p3967 odd no31 excluded unique31 e3 member smin smax gap more
  · rintro ⟨A, bound⟩
    use A
    intro n perfect nonsq S support admissible cap four three five seven nineteen extend sixteen residue thirtyone small p607 p223 no433 no991 no1213 no1783 p3967 odd no31 excluded unique31 e3 member smin smax gap more
    exact bound n ⟨perfect, nonsq, S, support, admissible, cap, four, three, five, seven, nineteen, extend, sixteen, residue, thirtyone, small, p607, p223, no433, no991, no1213, no1783, p3967, odd, no31, excluded, unique31, e3, member, smin, smax, gap, more⟩

theorem h2_iff_bounded_prime_count : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H1_R1.H2 ↔
    ∃ K : ℕ, ∀ n ∈ candidates, n.primeFactors.card ≤ K := by
  rw [exact_family]
  constructor
  · rintro ⟨A, bound⟩
    refine ⟨A+2, fun n hn => ?_⟩
    have perfect : Erdos1052.IsUnitaryPerfect n := hn.1
    exact (card_primeFactors_le perfect).trans (Nat.add_le_add_right (bound n hn) 2)
  · rintro ⟨K, bound⟩
    have finite : candidates.Finite := by
      apply ((Set.finite_Iic K).biUnion (fun k _ => finite_card_primeFactors k)).subset
      intro n hn
      apply Set.mem_iUnion₂.mpr
      exact ⟨n.primeFactors.card, bound n hn, hn.1, rfl⟩
    classical
    exact ⟨finite.toFinset.sup (padicValNat 2), fun n hn =>
      Finset.le_sup (f:=padicValNat 2) (finite.mem_toFinset.mpr hn)⟩

theorem h2_iff_finite : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H1_R1.H2 ↔ candidates.Finite := by
  constructor
  · intro h
    obtain ⟨K,bound⟩ := h2_iff_bounded_prime_count.mp h
    apply ((Set.finite_Iic K).biUnion (fun k _ => finite_card_primeFactors k)).subset
    intro n hn
    exact Set.mem_iUnion₂.mpr ⟨n.primeFactors.card, bound n hn, hn.1, rfl⟩
  · intro finite
    classical
    exact exact_family.mpr ⟨finite.toFinset.sup (padicValNat 2), fun n hn =>
      Finset.le_sup (f:=padicValNat 2) (finite.mem_toFinset.mpr hn)⟩
end Erdos1052H2Audit
#print axioms Erdos1052H2Audit.h2_iff_bounded_prime_count
#print axioms Erdos1052H2Audit.h2_iff_finite
