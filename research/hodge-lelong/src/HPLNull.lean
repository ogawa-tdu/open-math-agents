import Mathlib

/-! The image of a lower-dimensional real parameter space is Haar-null.
Only pointwise C¹ regularity on the set is needed.  The set may be arbitrary. -/

noncomputable section
namespace OMA.HodgeLelong
open MeasureTheory MeasureTheory.Measure Set Module
open scoped MeasureTheory ENNReal NNReal Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ F] in
theorem dimH_image_of_lt {f : E → F} {s : Set E} (h : ∀ x ∈ s, ContDiffAt ℝ 1 f x)
    (dim : finrank ℝ E < finrank ℝ F) : dimH (f '' s) < finrank ℝ F := by
  have le : dimH (f '' s) ≤ dimH s := by
    refine dimH_image_le_of_locally_lipschitzOn fun x hx => ?_
    obtain ⟨C,t,ht,hC⟩ := (h x hx).exists_lipschitzOnWith
    exact ⟨C,t,mem_nhdsWithin_of_mem_nhds ht,hC⟩
  calc
    _ ≤ dimH (univ : Set E) := le.trans (dimH_mono (subset_univ _))
    _ = finrank ℝ E := Real.dimH_univ_eq_finrank E
    _ < (finrank ℝ F : ℝ≥0∞) := by
      exact_mod_cast dim

theorem volume_image_of_lt [MeasureSpace F] [BorelSpace F]
    [Measure.IsAddHaarMeasure (volume : Measure F)] {f : E → F} {s : Set E}
    (h : ∀ x ∈ s, ContDiffAt ℝ 1 f x) (dim : finrank ℝ E < finrank ℝ F) :
    volume (f '' s) = 0 := by
  apply measure_zero_of_dimH_lt (d := (finrank ℝ F : ℝ≥0))
  · rw [NNReal.coe_natCast]
    exact absolutelyContinuous_isAddHaarMeasure _ _
  · rw [ENNReal.coe_natCast]
    exact dimH_image_of_lt h dim

end OMA.HodgeLelong
