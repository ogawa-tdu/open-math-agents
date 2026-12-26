import HPLMassParts
import HPLMassLimit
import HPLMassScale

/-! Poincaré–Lelong for the coordinate on the complex line.
Area is ordinary Lebesgue measure and the Laplacian has positive second
derivatives, so the mass at the origin is exactly +2π. -/
noncomputable section
namespace OMA.HodgeLelong
open MeasureTheory Filter Set Metric Complex
open scoped Topology ContDiff


theorem log_mass {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    (∫ z : ℂ, (Real.log ‖z‖ : ℂ) * lap f z) = (2 * Real.pi : ℂ) * f 0 := by
  refine tendsto_nhds_unique (softLog_tendsto (lap_cont hf) (lap_compact hc))
    ((regularMass_tendsto hf.continuous hc).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (softLog_by_parts hf hc ht).symm


end OMA.HodgeLelong
