import Mathlib

/-! Restrict a germ at the vertex of a complex cone to each line.
One-dimensional uniqueness suffices, even though a multilinear Taylor
expansion in higher dimension need not be symmetric. -/
noncomputable section
namespace OMA.HodgeLelong
open Filter
open scoped Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {f : E → ℂ} {p : FormalMultilinearSeries ℂ E ℂ}

theorem on_ray (hf : HasFPowerSeriesAt f p 0) (z : E) :
    (∀ᶠ t : ℂ in 𝓝 0, f (t • z) = 0) ↔ ∀ k, p k (fun _ => z) = 0 := by
  let u : ℂ →L[ℂ] E := (ContinuousLinearMap.id ℂ ℂ).smulRight z
  have hu : HasFPowerSeriesAt f p (u 0) := by rwa [map_zero]
  have hc : HasFPowerSeriesAt (f ∘ u) (p.compContinuousLinearMap u) 0 :=
    HasFPowerSeriesAt.compContinuousLinearMap (u := u) hu
  constructor
  · intro h k
    have he : p.compContinuousLinearMap u = 0 := hc.eq_zero_of_eventually h
    have hz : (p.compContinuousLinearMap u) k (fun _ => 1) = 0 := by rw [he]; rfl
    change p k (fun _ => (1 : ℂ) • z) = 0 at hz
    simpa only [one_smul] using hz
  · intro h
    have he : p.compContinuousLinearMap u = 0 := by
      funext k
      apply ContinuousMultilinearMap.ext
      intro v
      change p k (fun i => v i • z) = 0
      exact ((p k).map_smul_univ v (fun _ => z)).trans (by rw [h,smul_zero])
    rw [he] at hc
    exact hc.eventually_eq_zero

end OMA.HodgeLelong
