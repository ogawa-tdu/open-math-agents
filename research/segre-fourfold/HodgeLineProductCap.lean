import HodgeProjectiveLineCycle
import HodgeProductCapClasses
import HodgeShuffleHomology

namespace OMA.ProjectiveLineCycle
open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles OMA.SegreGeometry OMA.SegreProducts OMA.SegreChains

abbrev lineSquare : Set (HSpace 2 × HSpace 2) := planeCoordinates {0,1} ×ˢ planeCoordinates {0,1}

theorem infinityPoint_mem_line : infinityPoint ∈ planeCoordinates {0,1} := by
  refine ⟨![1,0,0],fun h => one_ne_zero (congrFun h 0),rfl,?_⟩
  intro i hi
  fin_cases i <;> simp_all

noncomputable def lineSquareCycle : fourCycles lineSquare :=
  shuffleCycles _ _ explicitLineCycle explicitLineCycle

noncomputable def leftInfinityCycle : twoCycles lineSquare :=
  ⟨pushAlong (atLeft infinityPoint) 2 explicitLineCycle.val,
    pushAlong_supported (X := planeCoordinates {0,1}) (Y := lineSquare) (atLeft infinityPoint)
      (fun _ hx => ⟨infinityPoint_mem_line,hx⟩) _ explicitLineCycle.property.1, by
      change boundary 1 (pushAlong _ 2 explicitLineCycle.val) = 0
      rw [pushAlong_boundary,(show boundary 1 explicitLineCycle.val = 0 from explicitLineCycle.property.2),
        map_zero]⟩

noncomputable def rightInfinityCycle : twoCycles lineSquare :=
  ⟨pushAlong (atRight infinityPoint) 2 explicitLineCycle.val,
    pushAlong_supported (X := planeCoordinates {0,1}) (Y := lineSquare) (atRight infinityPoint)
      (fun _ hx => ⟨hx,infinityPoint_mem_line⟩) _ explicitLineCycle.property.1, by
      change boundary 1 (pushAlong _ 2 explicitLineCycle.val) = 0
      rw [pushAlong_boundary,(show boundary 1 explicitLineCycle.val = 0 from explicitLineCycle.property.2),
        map_zero]⟩

theorem explicitLineCycle_last {s : Simplex 2 (HSpace 2)} (hs : s ∈ explicitLineCycle.val.support) :
    lastVertex s = infinityPoint := by
  classical
  by_cases h : s = lineSimplex
  · subst s
    exact (lineSimplex_eq_infinity_iff _).mpr (by simp [triangleMin])
  by_cases hconst : s = ContinuousMap.const _ infinityPoint
  · subst s
    rfl
  have hn := Finsupp.mem_support_iff.mp hs
  simp [explicitLineCycle,unitChain,Ne.symm h,Ne.symm hconst] at hn

/-- The shuffle cap reduces to two terms before the homology quotient: both triangles
in the corrected projective-line cycle have terminal vertex at infinity. -/
theorem normalized_lineSquare_cap {α β : Simplex 2 (HSpace 2) → ℚ}
    (hα : IsTwoCocycleOn (planeCoordinates {0,1}) α) (hβ : IsTwoCocycleOn (planeCoordinates {0,1}) β) :
    capTwo 2 (productTwo (normalizeTwo α) (normalizeTwo β)) lineSquareCycle.val =
      chainValue α explicitLineCycle.val • leftInfinityCycle.val +
      chainValue β explicitLineCycle.val • rightInfinityCycle.val := by
  let a := explicitLineCycle
  change capTwo 2 _ (shuffle22 a.val a.val) = _
  rw [cap_shuffle22 hα hβ a.val a.property.1 a.val a.property.1]
  apply congrArg₂ (· + ·)
  · calc
      _ = ∑ s ∈ a.val.support, (a.val s * normalizeTwo α s) • leftInfinityCycle.val := by
        apply Finset.sum_congr rfl
        intro s hs
        rw [explicitLineCycle_last hs]
        rfl
      _ = _ := by rw [← Finset.sum_smul,← chainValue_sum,normalization_on_cycle α a.val a.property.2]
  · calc
      _ = ∑ s ∈ a.val.support, (a.val s * normalizeTwo β s) • rightInfinityCycle.val := by
        apply Finset.sum_congr rfl
        intro s hs
        rw [explicitLineCycle_last hs]
        rfl
      _ = _ := by rw [← Finset.sum_smul,← chainValue_sum,normalization_on_cycle β a.val a.property.2]

theorem lineSquare_cap {α β : Simplex 2 (HSpace 2) → ℚ}
    (hα : IsTwoCocycleOn (planeCoordinates {0,1}) α) (hβ : IsTwoCocycleOn (planeCoordinates {0,1}) β) :
    capFourHomology lineSquare (productTwo α β) (productTwo_closed hα hβ)
      (fourCycleClass _ lineSquareCycle) =
      chainValue α explicitLineCycle.val • twoCycleClass _ leftInfinityCycle +
      chainValue β explicitLineCycle.val • twoCycleClass _ rightInfinityCycle := by
  rw [product_normalization_cap hα hβ,capFourHomology_class,← map_smul,← map_smul,← map_add]
  apply congrArg (twoCycleClass lineSquare)
  exact Subtype.ext (normalized_lineSquare_cap hα hβ)

end OMA.ProjectiveLineCycle
