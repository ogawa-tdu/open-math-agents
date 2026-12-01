import PhaseLinking.Calibration
import PhaseLinking.ExpectedBound
import PhaseLinking.RawSamples
import PhaseLinking.StarBound
import PhaseLinking.StarExample
import PhaseLinking.TriangleCalibration
import PhaseLinking.TriangleScoreMean
import PhaseLinking.TriangleScoreTails
import PhaseLinking.ChannelComparison
import PhaseLinking.JointScaling

namespace PhaseLinking

open MeasureTheory

/-- With three independent circular Gaussian channels and two samples, the optimized
phase-linking score exceeds or equals 3√3/2 with probability exactly 5/6. -/
theorem twoLook_optimized_probability :
    (twoLookGaussian.prod (twoLookGaussian.prod twoLookGaussian))
      {p : TwoLookRow × TwoLookRow × TwoLookRow |
        3 * Real.sqrt 3 / 2 ≤ twoLookScore p.1 p.2.1 p.2.2} = ENNReal.ofReal (5 / 6) := by
  rw [twoLook_score_measure_eq_closure_measure ae_three_inner_ne_zero, twoLook_closure_probability]

/-- In the original flat data model all twelve real components are independent
N(0,1/2) variables and the score is optimized on the complete triangle. -/
theorem gaussian_sample_triangle_probability :
    (noiseLaw 3 2) {z | 3 * Real.sqrt 3 / 2 ≤ optimizedScore (fun _ => 1) z} =
      ENNReal.ofReal (5 / 6) :=
  (raw_score_threshold_probability _).trans twoLook_optimized_probability

theorem gaussian_triangle_expected_score_lower_bound :
    (1 + 5 * Real.sqrt 3) / 4 ≤ ∫ p, twoLookScore p.1 p.2.1 p.2.2
      ∂(twoLookGaussian.prod (twoLookGaussian.prod twoLookGaussian)) :=
  twoLook_expectation_lower_bound twoLook_optimized_probability

end PhaseLinking
