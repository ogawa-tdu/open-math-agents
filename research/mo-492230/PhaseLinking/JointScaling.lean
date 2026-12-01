import PhaseLinking.CompleteNoiseFloor
import PhaseLinking.CompleteMomentBound
import PhaseLinking.FourCycleNoise

/-! Joint scaling law for the optimized Gaussian complete-graph score per edge. -/

namespace PhaseLinking

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
noncomputable section

/-- Along arbitrary sequences, the expected fraction of a perfect score tends to zero
exactly when both channel count and independent sample size tend to infinity. -/
theorem meanEdgeScore_tendsto_zero_iff (n m : ℕ → ℕ) (hn : ∀ j, 2 ≤ n j) (hm : ∀ j, 1 ≤ m j) :
    Tendsto (fun j => meanEdgeScore (n j) (m j)) atTop (𝓝 0) ↔
      Tendsto n atTop atTop ∧ Tendsto m atTop atTop := by
  have hlo (j : ℕ) := complete_noise_floors (hn j) (hm j)
  constructor
  · intro h
    constructor
    · apply tendsto_atTop.2
      intro N
      filter_upwards [h.eventually_lt_const (by positivity : (0:ℝ) < 2/((N:ℝ)+1))] with j hj
      by_contra! hsmall
      have hnj : 0 < (n j : ℝ) := by exact_mod_cast (by have := hn j; omega : 0 < n j)
      have hcmp : (n j : ℝ) ≤ (N:ℝ)+1 := by exact_mod_cast (by omega : n j ≤ N+1)
      exact (not_lt_of_ge ((div_le_div_of_nonneg_left (by norm_num) hnj hcmp).trans (hlo j).1)) hj
    · apply tendsto_atTop.2
      intro K
      filter_upwards [h.eventually_lt_const (starCoefficient_pos (m := K+1) (by omega))] with j hj
      by_contra! hsmall
      obtain ⟨l,hl⟩ : ∃ l, m j = l+1 := ⟨m j-1, by have := hm j; omega⟩
      have hc : starCoefficient (K+1) ≤ starCoefficient (m j) := by
        rw [hl]
        exact starCoefficient_antitone_pos (by omega : l ≤ K)
      exact (not_lt_of_ge (hc.trans (hlo j).2)) hj
  · rintro ⟨hN,hM⟩
    let q := fun j => meanEdgeScore (n j) (m j)
    have h0 : Tendsto (fun j => 32/(n j:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hN)
    have h1 := (fourCycleMean_tendsto.comp hM).abs
    have hlim : Tendsto (fun j => 32/(n j:ℝ) + 16*|fourCycleMean (m j)|) atTop (𝓝 0) := by
      simpa using h0.add (h1.const_mul 16)
    have hq : Tendsto (fun j => q j ^ 4) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
        (fun _ => by positivity) (fun j => meanEdgeScore_fourth_le (hn j))
    have hnn (j) : 0 ≤ q j := le_trans (by positivity) (hlo j).1
    have hs (j) : Real.sqrt (Real.sqrt (q j ^ 4)) = q j := by
      rw [show q j ^ 4 = ((q j)^2)^2 by ring, Real.sqrt_sq (sq_nonneg _), Real.sqrt_sq (hnn j)]
    simpa only [hs, Real.sqrt_zero] using hq.sqrt.sqrt

end
end PhaseLinking
