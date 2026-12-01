import PhaseLinking.ChannelAveraging
import PhaseLinking.ChannelConflict
import PhaseLinking.NonrealTriangle

/-! Channel-count monotonicity for the complete graph under complex Gaussian noise. -/

namespace PhaseLinking

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section

private theorem deleteChannel_preserves {n m : ℕ} (h : Fin (n+1)) :
    MeasurePreserving (deleteChannel (m := m) h) (noiseLaw (n+1) m) (noiseLaw n m) :=
  noiseLaw_select_rows ⟨h.succAbove, Fin.succAbove_right_injective⟩

/-- At two or more samples the leave-one-out inequality is strict almost surely. -/
theorem gaussian_delete_score_ae_lt {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    ∀ᵐ z ∂noiseLaw (n+1) (k+2), ((n:ℝ)-1) * optimizedScore (fun _ => 1) z <
      ∑ h : Fin (n+1), optimizedScore (fun _ => 1) (deleteChannel h z) := by
  let r : Fin 3 ↪ Fin (n+1) := ⟨fun i => ⟨i.val, by omega⟩,
    fun i j h => Fin.ext (congrArg (fun v : Fin (n+1) => v.val) h)⟩
  have hp := noiseLaw_select_rows (m := k+2) r
  have h := hp.quasiMeasurePreserving.tendsto_ae (gaussian_triangle_product_ae_nonreal k)
  filter_upwards [h] with z hz
  apply delete_score_lt_of_nonreal (by omega) z (a := r 0) (b := r 1) (c := r 2)
    (show (0:Fin 3).val < (1:Fin 3).val by decide)
    (show (1:Fin 3).val < (2:Fin 3).val by decide)
  exact hz

/-- One sample makes all phase differences consistent, at every channel count. -/
theorem meanEdgeScore_one_sample {n : ℕ} (hn : 2 ≤ n) : meanEdgeScore n 1 = 1 := by
  rw [meanEdgeScore, completeGraphExpectedScore, expected_optimizedScore_one_sample _ (fun _ => zero_le_one)]
  simp [card_channel_edges, (Nat.choose_pos hn).ne']

/-- At every fixed sample size of at least two, adding a channel strictly decreases
the expected fraction of the maximum possible complete-graph score. -/
theorem meanEdgeScore_succ_lt {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) :
    meanEdgeScore (n+1) m < meanEdgeScore n m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k+2 := ⟨m-2, by omega⟩
  let μ := noiseLaw (n+1) (k+2)
  let D := fun (h : Fin (n+1)) (z : Observations (n+1) (k+2)) =>
    optimizedScore (fun _ => 1) (deleteChannel h z)
  have hI (h : Fin (n+1)) : Integrable (D h) μ :=
    ((deleteChannel_preserves h).integrable_comp
      (measurable_optimizedScore _).aestronglyMeasurable).mpr (integrable_optimizedScore _)
  have he (h : Fin (n+1)) : ∫ z, D h z ∂μ = completeGraphExpectedScore n (k+2) := by
    have hp := deleteChannel_preserves (m := k+2) h
    rw [completeGraphExpectedScore, ← hp.map_eq, integral_map hp.measurable.aemeasurable
      (measurable_optimizedScore _).aestronglyMeasurable]
  have hi := integral_lt_of_ae_lt (μ := μ) ((integrable_optimizedScore _).const_mul ((n:ℝ)-1))
    (integrable_finsetSum Finset.univ (fun h _ => hI h)) (gaussian_delete_score_ae_lt hn k)
  change (∫ z, ((n:ℝ)-1)*optimizedScore (fun _ => 1) z ∂μ) < ∫ z, ∑ h, D h z ∂μ at hi
  rw [integral_const_mul, integral_finsetSum _ (fun h _ => hI h)] at hi
  simp only [he, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one] at hi
  exact normalize_channel_inequality hn hi

theorem meanEdgeScore_strictAnti {m : ℕ} (hm : 2 ≤ m) :
    StrictAnti (fun k => meanEdgeScore (k+2) m) :=
  strictAnti_nat_of_succ_lt (fun k => meanEdgeScore_succ_lt (n := k+2) (by omega) hm)

/-- Classify the strict drop at all positive sample sizes. -/
theorem meanEdgeScore_succ_lt_iff {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) :
    meanEdgeScore (n+1) m < meanEdgeScore n m ↔ 2 ≤ m := by
  refine ⟨fun h => ?_, meanEdgeScore_succ_lt hn⟩
  by_contra! hsmall
  have : m = 1 := by omega
  subst m
  rw [meanEdgeScore_one_sample (by omega), meanEdgeScore_one_sample hn] at h
  exact lt_irrefl _ h

/-- The three-channel expected fraction bounds every larger complete graph. -/
theorem meanEdgeScore_le_triangle {n m : ℕ} (hn : 3 ≤ n) (hm : 1 ≤ m) :
    meanEdgeScore n m ≤ triangleExpectedScore m / 3 := by
  have he : meanEdgeScore 3 m = triangleExpectedScore m / 3 := by
    change _ / ((Nat.choose 3 2 : ℕ) : ℝ) = _ / 3
    norm_num [Nat.choose]
    rfl
  rw [← he]
  by_cases h : m = 1
  · subst m
    rw [meanEdgeScore_one_sample (by omega), meanEdgeScore_one_sample (by decide)]
  · obtain ⟨k, rfl⟩ : ∃ k, n = k+2 := ⟨n-2, by omega⟩
    exact (meanEdgeScore_strictAnti (by omega : 2 ≤ m)).antitone (show 1 ≤ k by omega)

/-- The many-sample triangle benchmark bounds the expected fraction uniformly
over all complete graphs on at least three channels. -/
theorem eventually_all_channel_means_lt {b : ℝ} (hb : 3 * Real.sqrt 3 / (2 * Real.pi) < b) :
    ∀ᶠ m in atTop, ∀ n, 3 ≤ n → meanEdgeScore n m < b := by
  have h := triangleExpectedScore_tendsto.div_const 3
  rw [show 9 * Real.sqrt 3 / (2 * Real.pi) / 3 = 3 * Real.sqrt 3 / (2 * Real.pi) by ring] at h
  filter_upwards [eventually_ge_atTop (1:ℕ), h.eventually_lt_const hb] with m hm hlim
  exact fun n hn => (meanEdgeScore_le_triangle hn hm).trans_lt hlim

end
end PhaseLinking
