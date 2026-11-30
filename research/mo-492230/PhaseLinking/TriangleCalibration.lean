import PhaseLinking.TriangleThreshold
import PhaseLinking.ThresholdSequence
import PhaseLinking.ThresholdRate

/-! Finite-sample and asymptotic calibration of the observed unit-weight triangle. -/

namespace PhaseLinking

open Filter MeasureTheory
open scoped Topology
noncomputable section

/-- Null probability that the optimized three-channel score reaches 3√3/2
when each channel supplies `m` independent complex Gaussian samples. -/
def triangleHighProbability (m : ℕ) : ℝ :=
  (noiseLaw 3 m).real {z | 3 * Real.sqrt 3 / 2 ≤ optimizedScore (fun _ => 1) z}

theorem triangleHighProbability_eq (k : ℕ) :
    triangleHighProbability (k+1) = triangleThresholdProbability k := by
  have h := (overlapMean_pos k).le
  rw [triangleHighProbability, triangleThresholdProbability, measureReal_def,
    gaussian_triangle_threshold_probability, ENNReal.toReal_ofReal (by positivity)]

theorem triangleHighProbability_integral (k : ℕ) :
    triangleHighProbability (k+1) = (1 + ∫ t in (0:ℝ)..1, (1-t^2)^k) / 2 :=
  triangleHighProbability_eq k

theorem triangleHighProbability_strictAnti : StrictAnti (fun k => triangleHighProbability (k+1)) := by
  simpa only [triangleHighProbability_eq] using triangleThresholdProbability_strictAnti

theorem triangleHighProbability_tendsto :
    Tendsto (fun k => triangleHighProbability (k+1)) atTop (𝓝 (1/2)) := by
  simpa only [triangleHighProbability_eq] using triangleThresholdProbability_tendsto

/-- The first sample size with a null exceedance probability of at most 55% is 79. -/
theorem triangleHighProbability_le_eleven_twentieths_iff {m : ℕ} (hm : 0 < m) :
    triangleHighProbability m ≤ 11/20 ↔ 79 ≤ m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [triangleHighProbability_eq]
  exact (triangleThresholdProbability_le_eleven_twentieths_iff k).trans (by omega)

/-- The excess above one half decays as √π/(4√m), with the sharp leading constant. -/
theorem triangleHighProbability_scaled_limit :
    Tendsto (fun k : ℕ => Real.sqrt ((k:ℝ)+1) * (triangleHighProbability (k+1) - 1/2))
      atTop (𝓝 (Real.sqrt Real.pi / 4)) := by
  have he (k : ℕ) : triangleHighProbability (k+1) - 1/2 = overlapMean k / 2 := by
    rw [triangleHighProbability_eq, triangleThresholdProbability]
    ring
  simpa only [he] using tendsto_scaled_half_overlap

end
end PhaseLinking
