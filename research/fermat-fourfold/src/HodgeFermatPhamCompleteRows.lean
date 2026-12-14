import HodgeFermatPhamRowTransport
import HodgeFermatPhamZeroIntersections
import HodgeFermatPhamUnimodularTests

/-! Geometric realization of both Degtyarev–Shimada rows by evaluating
the 21 plane functionals on the two ordered Pham classes. -/
namespace OMA.FermatFourfold.Pham
open OMA.HodgeFourCycles RowSwap
noncomputable section

namespace RowTransport

private theorem calibrated (b : Bool) (i : Fin 21) (m : Fin 3) (h : Needed b i m) :
    (yangYuPlane i).intersectionFunctional
      (moveFourHomology (RowRotation.rotate b) (moveFourHomology (spin i m) (dsOrderedClass false))) =
    if m = 1 then 0 else if m = 2 then -(predicted b i : ℚ) else (predicted b i : ℚ) := by
  obtain ⟨hw,hs⟩ := word_data b i m h
  rw [transport b i m h,permute_word _ hw,map_smul,smul_eq_mul]
  by_cases hm : m = 1
  · rw [if_pos hm, refIndex, if_pos hm, intersection_zero_of_predicted_zero false 20 (by decide),
      mul_zero]
  rw [if_neg hm,refIndex,if_neg hm,PlaneCalibration.ds_first_intersection_one,mul_one,
    hs.resolve_left hm]
  by_cases h₂ : m = 2 <;> simp [h₂]

/-- At phase 1, the first rotation misses the anchor and the second
reduces to the positive calibration up to the permutation sign. The
three-term relation fixes the sign of the original class. -/
theorem nonzero_case (b : Bool) (i : Fin 21) (hn : predicted b i ≠ 0) :
    (yangYuPlane i).intersectionFunctional (dsOrderedClass b) = (predicted b i : ℚ) := by
  rcases anchor_cases b i hn with h | h
  · have e := calibrated b i 0 ⟨hn,Or.inl ⟨h,rfl⟩⟩
    rw [spin,if_pos rfl,moveFourHomology_id,RowRotation.orderedClass,
      if_neg (by decide : (0 : Fin 3) ≠ 1), if_neg (by decide : (0 : Fin 3) ≠ 2)] at e
    exact e
  · let F := (yangYuPlane i).intersectionFunctional.comp (moveFourHomology (RowRotation.rotate b))
    have h₁ := calibrated b i 1 ⟨hn,Or.inr ⟨h,by decide⟩⟩
    have h₂ := calibrated b i 2 ⟨hn,Or.inr ⟨h,by decide⟩⟩
    simp only [spin,show (1 : Fin 3) ≠ 0 by decide, if_false,if_true] at h₁
    simp only [spin,show (2 : Fin 3) ≠ 0 by decide,show (2 : Fin 3) ≠ 1 by decide,
      if_false,if_true,← moveFourHomology_comp] at h₂
    have e := congrArg F (AxisRotation.norm_base (dsAnchorIndex i))
    rw [map_add,map_add,map_zero] at e
    simp only [F,LinearMap.comp_apply,RowRotation.orderedClass,h₁,h₂] at e
    linarith

end RowTransport

/-- Both complete rows on the official rational fourth homology. -/
theorem dsOrdered_intersection (b : Bool) (i : Fin 21) :
    (yangYuPlane i).intersectionFunctional (dsOrderedClass b) = (predicted b i : ℚ) := by
  by_cases h : predicted b i = 0
  · rw [intersection_zero_of_predicted_zero b i h,h,Int.cast_zero]
  exact RowTransport.nonzero_case b i h

/-- Both complete rows on the integral lifts. -/
theorem dsOrdered_integral_intersection (b : Bool) (i : Fin 21) :
    integralPlaneEvaluation (yangYuPlane i) (integralDsOrderedClass b) = predicted b i := by
  apply Int.cast_injective (α := ℚ)
  rw [dsOrdered_integral_plane_row,dsOrdered_intersection]

/-- Direct comparison with the signed product of the three local factors. -/
theorem dsOrdered_intersection_formula (b : Bool) (i : Fin 21) :
    (yangYuPlane i).intersectionFunctional (dsOrderedClass b) =
      (dsTranslatedRow (if b then Pi.single (5 : Fin 6) 1 else 0) i : ℚ) := by
  cases b <;> simp [dsOrdered_intersection,predicted,dsBaseRow_eq_formula,dsRotatedRow_eq_formula]

/-- The first two rows evaluate plane tests on integral Pham classes.
The other nineteen are the auxiliary incidence rows. -/
def geometricMixed : Matrix (Fin 21) (Fin 21) ℤ := fun i j =>
  if i = 0 then integralPlaneEvaluation (yangYuPlane j) (integralDsOrderedClass false)
  else if i = 1 then integralPlaneEvaluation (yangYuPlane j) (integralDsOrderedClass true)
  else auxiliaryIncidence i j

theorem geometricMixed_eq : geometricMixed = mixedPhamIncidence := by
  ext i j
  simp [geometricMixed,mixedPhamIncidence,dsOrdered_integral_intersection,predicted]

theorem geometricMixed_det : geometricMixed.det = -1 := by
  rw [geometricMixed_eq,mixedPhamIncidence_det]

end
end OMA.FermatFourfold.Pham
