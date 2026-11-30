import Mathlib

/-! A cosine bound for principal residual angles around a cycle. -/

namespace PhaseLinking

open Finset Real
open scoped BigOperators

private theorem sum_cos_le_of_le_half_pi {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ)
    (hx : ∀ i, x i ∈ Set.Icc 0 (π / 2)) :
    ∑ i, cos (x i) ≤ n * cos ((∑ i, x i) / n) := by
  have hN : (0 : ℝ) < n := by exact_mod_cast hn
  have h := strictConcaveOn_cos_Icc.concaveOn.le_map_sum
    (t := Finset.univ) (p := x) (w := fun _ => (n : ℝ)⁻¹)
    (by intros; positivity) (by simp [hN.ne'])
    (fun i _ => ⟨by linarith [(hx i).1, Real.pi_pos], (hx i).2⟩)
  simp only [smul_eq_mul, ← div_eq_inv_mul, ← Finset.sum_div] at h
  exact (div_le_iff₀ hN).mp h |>.trans_eq (mul_comm _ _)

private theorem cos_add_le_twice_cos_midpoint {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a+b ≤ π) :
    cos a + cos b ≤ 2 * cos ((a+b)/2) := by
  have hm : 0 ≤ cos ((a+b)/2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩
  rw [Real.cos_add_cos]
  nlinarith [mul_nonneg hm (sub_nonneg.mpr (Real.cos_le_one ((a-b)/2)))]

private theorem pair_le_sum {n : ℕ} (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i)
    {i j : Fin n} (hne : i ≠ j) : x i + x j ≤ ∑ k, x k := by
  calc
    x i + x j = ∑ k ∈ ({i,j} : Finset (Fin n)), x k := by simp [hne]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun k _ _ => hx k)

private theorem split_pair_sum {n : ℕ} (z : Fin n → ℝ) {i j : Fin n} (hne : j ≠ i) :
    ∑ k, z k = (∑ k ∈ (Finset.univ.erase i).erase j, z k) + z j + z i := by
  rw [Finset.sum_erase_add _ _ (by simpa using hne),
    Finset.sum_erase_add _ _ (Finset.mem_univ i)]

/-- If some angle exceeds π/2, pair it with another angle. Both resulting
midpoints belong to the interval of concavity of cosine, and their two cosine
terms sum to at least the original two terms. -/
private theorem sum_cos_le_of_sum_le_pi {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hs : ∑ i, x i ≤ π) :
    ∑ i, cos (x i) ≤ n * cos ((∑ i, x i) / n) := by
  by_cases hsmall : ∀ i, x i ≤ π / 2
  · exact sum_cos_le_of_le_half_pi (by omega) x (fun i => ⟨hx i, hsmall i⟩)
  obtain ⟨i, hi⟩ := not_forall.mp hsmall
  have hi' := lt_of_not_ge hi
  have hj_exists : ∃ j : Fin n, j ≠ i := by
    let a : Fin n := ⟨0, by omega⟩
    let b : Fin n := ⟨1, by omega⟩
    by_cases h : a = i
    · refine ⟨b, ?_⟩
      rw [← h]
      intro he
      have he' := congrArg Fin.val he
      simp [a,b] at he'
    · exact ⟨a,h⟩
  obtain ⟨j,hj⟩ := hj_exists
  let m := (x i + x j)/2
  let y : Fin n → ℝ := fun k => if k = i ∨ k = j then m else x k
  have hpair := (pair_le_sum x hx hj.symm).trans hs
  have hm : m ∈ Set.Icc 0 (π / 2) := ⟨by dsimp [m]; linarith [hx i,hx j],
    by dsimp [m]; linarith⟩
  have hy (k) : y k ∈ Set.Icc 0 (π / 2) := by
    dsimp [y]
    split_ifs with hk
    · exact hm
    · have h := (pair_le_sum x hx (fun hki => hk (Or.inl hki))).trans hs
      exact ⟨hx k, by linarith⟩
  have heq (f : ℝ → ℝ) :
      (∑ k ∈ (Finset.univ.erase i).erase j, f (y k)) =
        ∑ k ∈ (Finset.univ.erase i).erase j, f (x k) := by
    apply Finset.sum_congr rfl
    intro k hk
    obtain ⟨hkj,hrest⟩ := Finset.mem_erase.mp hk
    have hki := (Finset.mem_erase.mp hrest).1
    simp [y, hkj, hki]
  have hsum : ∑ k, y k = ∑ k, x k := by
    have hrest := heq id
    simp only [id_eq] at hrest
    rw [split_pair_sum y hj, split_pair_sum x hj, hrest]
    simp [y, m]
    ring
  have hcos : ∑ k, cos (x k) ≤ ∑ k, cos (y k) := by
    rw [split_pair_sum (fun k => cos (x k)) hj,
      split_pair_sum (fun k => cos (y k)) hj, heq cos]
    simp only [y, or_true, true_or, if_true]
    linarith [cos_add_le_twice_cos_midpoint (hx i) (hx j) hpair]
  exact hcos.trans (by simpa only [hsum] using sum_cos_le_of_le_half_pi (by omega) y hy)

/-- If the absolute principal residuals around a cycle cover an angle `d ≤ π`,
their cosine score is at most the score obtained by distributing `d` equally. -/
theorem sum_cos_le_cycle_bound {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℝ)
    (hx : ∀ i, x i ∈ Set.Icc 0 π) {d : ℝ} (hd : d ∈ Set.Icc 0 π)
    (hs : d ≤ ∑ i, x i) :
    ∑ i, cos (x i) ≤ n * cos (d / n) := by
  let T := ∑ i, x i
  by_cases hz : T = 0
  · have hd0 : d = 0 := le_antisymm (hs.trans_eq hz) hd.1
    simpa [hd0] using (Finset.sum_le_sum (s := Finset.univ) (fun (i : Fin n) _ =>
      Real.cos_le_one (x i)))
  have hT : 0 < T := lt_of_le_of_ne (Finset.sum_nonneg (fun i _ => (hx i).1)) (Ne.symm hz)
  let a := d / T
  have ha : 0 ≤ a := div_nonneg hd.1 hT.le
  have ha' : a ≤ 1 := (div_le_one hT).mpr hs
  let y := fun i => a * x i
  have hy (i) : 0 ≤ y i := mul_nonneg ha (hx i).1
  have hy' (i) : y i ≤ x i := mul_le_of_le_one_left (hx i).1 ha'
  have hy_sum : ∑ i, y i = d := by
    dsimp only [y]
    rw [← Finset.mul_sum]
    exact div_mul_cancel₀ _ hz
  calc
    ∑ i, cos (x i) ≤ ∑ i, cos (y i) :=
      Finset.sum_le_sum (fun i _ => Real.cos_le_cos_of_nonneg_of_le_pi (hy i) (hx i).2 (hy' i))
    _ ≤ n * cos ((∑ i, y i) / n) :=
      sum_cos_le_of_sum_le_pi hn y hy (hy_sum.le.trans hd.2)
    _ = _ := by rw [hy_sum]

end PhaseLinking
