import HodgeFermatPhamSecondSwapFunctional
import HodgeFermatPhamSecondSwapOrientation
import HodgeFermatPhamAnchorVertex
import HodgeFermatPhamIntegralTests

/-! Both ordered Pham cycles have a single common point with the second
Yang–Yu plane and have oriented intersection number zero there. -/
namespace OMA.FermatFourfold.Pham.SecondSwap
open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles
noncomputable section

/-- The actual plane functional on rational fourth homology vanishes for
both the base cycle and its rotation in the fifth coordinate. -/
theorem second_intersection_zero (b : Bool) :
    (yangYuPlane 1).intersectionFunctional (dsOrderedClass b) = 0 := by
  have h := intersection_invariant (dsOrderedClass b)
  rw [ordered_neg, map_neg] at h
  linarith

/-- The zero agrees with the corresponding entry in each sign row. -/
theorem second_intersections_eq_formula :
    (yangYuPlane 1).intersectionFunctional (dsOrderedClass false) = (dsBaseRow 1 : ℚ) ∧
    (yangYuPlane 1).intersectionFunctional (dsOrderedClass true) = (dsRotatedRow 1 : ℚ) := by
  rw [second_intersection_zero, second_intersection_zero]
  decide

theorem integral_second_intersection_zero (b : Bool) :
    integralPlaneEvaluation (yangYuPlane 1) (integralDsOrderedClass b) = 0 := by
  apply Int.cast_injective (α := ℚ)
  rw [dsOrdered_integral_plane_row, second_intersection_zero, Int.cast_zero]

/-- The two zero evaluations occur at the same explicit vertex of the
chambers as the positive intersection with the first plane. -/
theorem second_chambers_inter_plane (b : Bool) :
    (⋃ s : Finset (Fin 5), Set.range (dsOrderedChamber b s)) ∩ (yangYuPlane 1).carrier =
      {positiveVertex} := by
  rw [dsOrderedChambers_inter_plane b 1 (by decide)]
  have hv : dsAnchorVertex 1 = positiveVertex := by
    rw [dsAnchorVertex_coordinates]
    apply congrArg projPt
    funext j
    fin_cases j <;> rfl
  rw [hv]

end
end OMA.FermatFourfold.Pham.SecondSwap
