import HodgeFermatPhamSwapConjugation
import HodgeFermatPhamSwapSign
import HodgeFermatPhamZeroWitnesses
import HodgeFermatPhamIntegralTests

/-! All predicted zeros in the two Pham–Yang–Yu intersection rows, including
those where the chambers and the plane meet in a point. -/
namespace OMA.FermatFourfold.Pham.RowSwap
open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles
noncomputable section

/-- Any compatible non-anchor pair reverses the Pham class in its row. -/
theorem compatible_swap_neg (b : Bool) (P : PlaneData) (r : Fin 3) (s t : Fin 5)
    (hA : P.order (firstSlot r) = s.succ) (hB : P.order (secondSlot r) = t.succ)
    (hst : s ≠ t)
    (hphase : P.phase r * RowRotation.weight b (P.order (firstSlot r)) =
      RowRotation.weight b (P.order (secondSlot r))) :
    moveFourHomology (SwapPlane.onCubic P r) (dsOrderedClass b) = -(dsOrderedClass b) := by
  rw [← RowRotation.orderedClass b, moveFourHomology_comp, rotation_intertwines b P r hphase,
    ← moveFourHomology_comp, hA, hB, ordered_base_swap_neg s t hst, map_neg]

/-- The coordinate pair selected from each plane's three equations gives
a concrete plane-preserving symmetry that negates the corresponding class. -/
theorem selected_swap_neg (b : Bool) (i : Fin 21) (ha : dsAnchorExponent i ≠ 0)
    (hz : predicted b i = 0) :
    moveFourHomology (SwapPlane.onCubic (yangYuPlane i) (selectedPair b i)) (dsOrderedClass b) =
      -(dsOrderedClass b) := by
  obtain ⟨s,t,hA,hB,hst⟩ := selected_nonanchor b i ha hz
  exact compatible_swap_neg b _ _ s t hA hB hst (selected_phase b i ha hz)

/-- Each selected symmetry is an involution of the cubic that preserves
the plane and its oriented functional, and negates the given Pham class. -/
theorem selected_symmetry (b : Bool) (i : Fin 21) (ha : dsAnchorExponent i ≠ 0)
    (hz : predicted b i = 0) :
    let P := yangYuPlane i
    let g := SwapPlane.onCubic P (selectedPair b i)
    Function.Involutive g ∧ (∀ x : cubic, (g x).val ∈ P.carrier ↔ x.val ∈ P.carrier) ∧
      (∀ x, P.intersectionFunctional (moveFourHomology g x) = P.intersectionFunctional x) ∧
      moveFourHomology g (dsOrderedClass b) = -(dsOrderedClass b) :=
  ⟨SwapPlane.onCubic_involutive _ _, SwapPlane.plane_iff _ _,
    SwapPlane.intersection_invariant _ _, selected_swap_neg b i ha hz⟩

/-- Geometric zero evaluation, including all singleton-support intersections
in both rows. Disjoint support handles the forbidden anchor phase. -/
theorem intersection_zero_of_predicted_zero (b : Bool) (i : Fin 21) (hz : predicted b i = 0) :
    (yangYuPlane i).intersectionFunctional (dsOrderedClass b) = 0 := by
  by_cases ha : dsAnchorExponent i = 0
  · exact dsOrdered_intersection_zero b i ha
  · have h := SwapPlane.intersection_invariant (yangYuPlane i) (selectedPair b i) (dsOrderedClass b)
    rw [selected_swap_neg b i ha hz, map_neg] at h
    linarith

theorem integral_intersection_zero_of_predicted_zero (b : Bool) (i : Fin 21)
    (hz : predicted b i = 0) : integralPlaneEvaluation (yangYuPlane i) (integralDsOrderedClass b) = 0 := by
  apply Int.cast_injective (α := ℚ)
  rw [dsOrdered_integral_plane_row, intersection_zero_of_predicted_zero b i hz, Int.cast_zero]

/-- At each of the thirteen remaining entries, the union of the chamber
images meets the plane at its anchor vertex, and the oriented value is zero. -/
theorem thirteen_point_intersections (b : Bool) (i : Fin 21)
    (hi : i ∈ (if b then {3,4,5,10,11,14} else {3,5,6,10,14,15,16} : Finset (Fin 21))) :
    (⋃ s : Finset (Fin 5), Set.range (dsOrderedChamber b s)) ∩ (yangYuPlane i).carrier =
      {dsAnchorVertex i} ∧ (yangYuPlane i).intersectionFunctional (dsOrderedClass b) = 0 := by
  obtain ⟨_,ha,hz⟩ := (remaining_singleton_zeros b i).mpr hi
  exact ⟨dsOrderedChambers_inter_plane b i ha, intersection_zero_of_predicted_zero b i hz⟩

end
end OMA.FermatFourfold.Pham.RowSwap
