import HodgeFermatResidueTopCoefficient
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-! # Local integrability of the four-variable Bochner–Martinelli coefficients

The chart carries the sup norm on ℂ⁴. The Euclidean denominator dominates
its square, so the Euclidean coefficients are bounded by the inverse
seventh power of that sup norm, in real dimension eight.
-/
namespace OMA.FermatFourfold.Pham.Martinelli
open MeasureTheory
noncomputable section

abbrev V := Fin 4 → ℂ

def radiusSq (z : V) := ∑ j, ‖z j‖^2

def coefficient (i : Fin 4) (z : V) : ℂ := star (z i) / ((radiusSq z : ℂ)^4)

theorem radiusSq_nonneg (z : V) : 0 ≤ radiusSq z :=
  Finset.sum_nonneg fun j _ => sq_nonneg ‖z j‖

theorem norm_sq_le (z : V) : ‖z‖^2 ≤ radiusSq z := by
  have h : ‖z‖ ≤ Real.sqrt (radiusSq z) := by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    intro i
    exact (Real.le_sqrt (norm_nonneg _) (radiusSq_nonneg _)).mpr
      (Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => sq_nonneg ‖z j‖) (Finset.mem_univ i))
  simpa only [Real.sq_sqrt (radiusSq_nonneg _)] using pow_le_pow_left₀ (norm_nonneg _) h 2

theorem radiusSq_pos {z : V} (hz : z ≠ 0) : 0 < radiusSq z :=
  lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hz)) (norm_sq_le z)

theorem norm_coefficient (i : Fin 4) (z : V) :
    ‖coefficient i z‖ ≤ ‖z‖ ^ (-(7 : ℝ)) := by
  by_cases hz : z = 0
  · subst z
    simp [coefficient,radiusSq]
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hr := radiusSq_pos hz
  have hp := pow_le_pow_left₀ (sq_nonneg ‖z‖) (norm_sq_le z) 4
  rw [← pow_mul] at hp
  rw [coefficient,norm_div,norm_star,norm_pow,Complex.norm_real,Real.norm_of_nonneg hr.le,
    Real.rpow_neg hn.le,Real.rpow_ofNat]
  calc
    _ ≤ ‖z‖ / (radiusSq z)^4 := by grw [(pi_norm_le_iff_of_nonneg hn.le).mp le_rfl i]
    _ ≤ ‖z‖ / ‖z‖^(2*4) := div_le_div_of_nonneg_left hn.le (pow_pos hn _) hp
    _ = (‖z‖^7)⁻¹ := by field_simp

theorem coefficient_measurable (i : Fin 4) : Measurable (coefficient i) := by
  unfold coefficient radiusSq
  fun_prop

theorem real_dimension : Module.finrank ℝ V = 8 := by
  rw [finrank_real_of_complex]
  simp [V]

theorem coefficient_locallyIntegrable (i : Fin 4) :
    LocallyIntegrable (coefficient i) (volume : Measure V) := by
  apply locallyIntegrable_of_norm_le_rpow (μ := volume) (C := 1) (α := 7) (by rw [real_dimension]; decide)
    (by rw [real_dimension]; norm_num) _ (coefficient_measurable i).aestronglyMeasurable
  exact .of_forall fun z => by simpa only [one_mul] using norm_coefficient i z

end
end OMA.FermatFourfold.Pham.Martinelli
