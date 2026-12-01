import PhaseLinking.FourWalk
import PhaseLinking.Star
import PhaseLinking.ChannelContinuity

/-! Exchangeability and the two possible opposite-vertex collisions in a closed four-step walk. -/

namespace PhaseLinking

open MeasureTheory ProbabilityTheory
noncomputable section

@[fun_prop] theorem measurable_fourWalk {n m : ℕ} (i j k l : Fin n) :
    Measurable (fun z : Observations n m => fourWalk z i j k l) := by
  by_cases h : i = j ∨ j = k ∨ k = l ∨ l = i
  · simp [fourWalk, h]
  · simp only [fourWalk, if_neg h]
    have ha (s t : Fin n) : Measurable (fun z : Observations n m => (gram z s t).arg) :=
      Complex.measurable_arg.comp (continuous_gram s t).measurable
    exact Real.continuous_cos.measurable.comp ((((ha i j).add (ha j k)).add (ha k l)).add (ha l i))

theorem abs_fourWalk_le {n m : ℕ} (z : Observations n m) (i j k l : Fin n) :
    |fourWalk z i j k l| ≤ 1 := by
  unfold fourWalk
  split
  · norm_num
  · exact Real.abs_cos_le_one _

theorem integrable_fourWalk {n m : ℕ} (i j k l : Fin n) :
    Integrable (fun z => fourWalk z i j k l) (noiseLaw n m) := by
  apply (integrable_const (μ := noiseLaw n m) (1 : ℝ)).mono'
    (measurable_fourWalk i j k l).aestronglyMeasurable
  exact ae_of_all _ fun z => abs_fourWalk_le z i j k l

private theorem distinct_walk_mean {n m : ℕ} {i j k l : Fin n}
    (hij : i ≠ j) (hjk : j ≠ k) (hkl : k ≠ l) (hli : l ≠ i) (hik : i ≠ k) (hjl : j ≠ l) :
    ∫ z, fourWalk z i j k l ∂noiseLaw n m = fourCycleMean m := by
  let r : Fin 4 ↪ Fin n := ⟨![i,j,k,l], by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all⟩
  have hp := noiseLaw_select_rows (m := m) r
  rw [fourCycleMean, ← hp.map_eq, integral_map hp.measurable.aemeasurable
    (measurable_fourWalk 0 1 2 3).aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards with z
  simp [fourWalk, hij, hjk, hkl, hli]
  rfl

private theorem individual_walk_mean_le {n m : ℕ} (i j k l : Fin n) :
    (∫ z, fourWalk z i j k l ∂noiseLaw n m) ≤
      |fourCycleMean m| + (if i = k then 1 else 0) + (if j = l then 1 else 0) := by
  have hle : (∫ z, fourWalk z i j k l ∂noiseLaw n m) ≤ 1 := by
    have h := integral_mono (integrable_fourWalk i j k l) (integrable_const (μ := noiseLaw n m) (1 : ℝ))
      (fun z => (le_abs_self _).trans (abs_fourWalk_le z i j k l))
    simpa using h
  by_cases hik : i = k
  · split_ifs <;> linarith [abs_nonneg (fourCycleMean m)]
  by_cases hjl : j = l
  · simp only [if_neg hik, if_pos hjl, add_zero]
    linarith [abs_nonneg (fourCycleMean m)]
  simp only [if_neg hik, if_neg hjl, add_zero]
  by_cases bad : i = j ∨ j = k ∨ k = l ∨ l = i
  · simp [fourWalk, bad]
  · push Not at bad
    rw [distinct_walk_mean bad.1 bad.2.1 bad.2.2.1 bad.2.2.2 hik hjl]
    exact le_abs_self _

/-- Only opposite-vertex collisions can contribute a nonzero term outside the simple cycles.
Each of the two collision classes has at most `n^3` ordered members. -/
theorem fourthWalkMean_le_two (n m : ℕ) :
    (∫ z, ∑ i, ∑ j, ∑ k, ∑ l, fourWalk z i j k l ∂noiseLaw n m) ≤
      2 * (n:ℝ)^3 + (n:ℝ)^4 * |fourCycleMean m| := by
  have h₂ (i j : Fin n) : Integrable (fun z => ∑ k, ∑ l, fourWalk z i j k l) (noiseLaw n m) :=
    integrable_finsetSum _ (fun k _ => integrable_finsetSum _ (fun l _ => integrable_fourWalk i j k l))
  have h₃ (i : Fin n) : Integrable (fun z => ∑ j, ∑ k, ∑ l, fourWalk z i j k l) (noiseLaw n m) :=
    integrable_finsetSum _ (fun j _ => h₂ i j)
  rw [integral_finsetSum _ (fun i _ => h₃ i)]
  calc
    _ = ∑ i, ∑ j, ∑ k, ∑ l, ∫ z, fourWalk z i j k l ∂noiseLaw n m := by
      apply Finset.sum_congr rfl
      intro i _
      rw [integral_finsetSum _ (fun j _ => h₂ i j)]
      apply Finset.sum_congr rfl
      intro j _
      rw [integral_finsetSum _ (fun k _ => integrable_finsetSum _ (fun l _ => integrable_fourWalk i j k l))]
      exact Finset.sum_congr rfl (fun k _ => integral_finsetSum _ (fun l _ => integrable_fourWalk i j k l))
    _ ≤ ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        (|fourCycleMean m| + (if i = k then 1 else 0) + (if j = l then 1 else 0)) :=
      Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ =>
        Finset.sum_le_sum (fun k _ => Finset.sum_le_sum (fun l _ => individual_walk_mean_le i j k l))))
    _ = _ := by
      simp [Finset.sum_add_distrib, nsmul_eq_mul]
      ring

end
end PhaseLinking
