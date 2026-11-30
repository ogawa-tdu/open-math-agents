import HodgePullOnCarrier
import HodgeLineProductCap
import HodgeQuadraticCycle
import HodgeSegreBridge

namespace OMA.SegreAssembly
open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles OMA.SegreGeometry
open OMA.SegreProducts OMA.SegreChains OMA.SegreTransport OMA.ProjectiveLineCycle
open OMA.SegreQuadratic OMA.ProjectorCells

private theorem quadratic_axis {i : C(HSpace 2,HSpace 2 × HSpace 2)}
    (hi : Set.MapsTo i (planeCoordinates {0,1}) lineSquare)
    (h : ∀ x : ↥(planeCoordinates {0,1}), (quadraticMap ⟨i x.val, hi x.property⟩).val = x.val) :
    moveChain quadraticMap 2 (pushAlong i 2 explicitLineCycle.val) = explicitLineCycle.val := by
  classical
  let c := explicitLineCycle.val
  have he : (∑ s ∈ c.support, Finsupp.single s (c s)) = c := Finsupp.sum_single _
  change moveChain quadraticMap 2 (pushAlong i 2 c) = c
  rw [← he, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro s hs
  have hsL := explicitLineCycle.property.1 s (Finsupp.mem_support_iff.mp hs)
  rw [pushAlong_single, moveChain_single_on quadraticMap (i.comp s) (fun t => hi (hsL t))]
  apply congrArg (fun u => Finsupp.single u _)
  apply ContinuousMap.ext
  intro t
  exact h ⟨s t,hsL t⟩

theorem quadratic_rulings :
    moveTwoHomology quadraticMap (twoCycleClass _ leftInfinityCycle) =
      twoCycleClass _ (widenLine explicitLineCycle) ∧
    moveTwoHomology quadraticMap (twoCycleClass _ rightInfinityCycle) =
      twoCycleClass _ (widenLine explicitLineCycle) := by
  constructor <;> apply congrArg (twoCycleClass projectorPlane) <;> apply Subtype.ext
  · exact quadratic_axis (i := atLeft infinityPoint) (fun _ h => ⟨infinity_mem,h⟩) quadraticMap_infinity_left
  · exact quadratic_axis (i := atRight infinityPoint) (fun _ h => ⟨h,infinity_mem⟩) quadraticMap_infinity_right

/-- This is the cochain comparison for the pullback of O(1) by binary
quadratic multiplication: the sum of the two factor representatives agrees
up to a coboundary on the product of the actual coordinate lines. -/
def quadraticPullbackAdditive (φ : Simplex 2 (HSpace 2) → ℚ) : Prop :=
  ∃ ψ : Simplex 1 (HSpace 2 × HSpace 2) → ℚ,
    ∀ s : Simplex 2 (HSpace 2 × HSpace 2), (∀ t, s t ∈ lineSquare) →
      pullOnCarrier quadraticMap φ s - productTwo φ φ s = coboundaryOne ψ s

theorem named_plane_cap {φ : Simplex 2 (HSpace 2) → ℚ} (hφ : IsTwoCocycleOn projectorPlane φ)
    (hadd : quadraticPullbackAdditive φ) (hdegree : normalizeTwo φ lineSimplex = 1) :
    capFourHomology _ φ hφ (fourCycleClass _ namedPlaneCycle) =
      twoCycleClass _ (widenLine explicitLineCycle) := by
  have hl := restrictTwoCocycle (planeCoordinates_subset ({0,1} : Finset (Fin 3))) hφ
  obtain ⟨ψ,hψ⟩ := hadd
  have he := capFourHomology_eq_of_coboundary lineSquare _ _ (pullOnCarrier_closed quadraticMap hφ)
    (productTwo_closed hl hl) ψ hψ
  have hd := (explicitLineCycle_value φ).trans hdegree
  change capFourHomology _ φ hφ (fourCycleClass _ ((1/2:ℚ) • moveFourCycles quadraticMap
    OMA.SegreQuadratic.lineSquareCycle)) = _
  rw [map_smul,map_smul]
  change (1/2:ℚ) • capFourHomology _ φ hφ (moveFourHomology quadraticMap
    (fourCycleClass lineSquare OMA.ProjectiveLineCycle.lineSquareCycle)) = _
  rw [cap_pullOnCarrier quadraticMap hφ, he, lineSquare_cap hl hl, hd]
  simp only [one_smul, map_add, quadratic_rulings.1, quadratic_rulings.2, ← two_smul ℚ, smul_smul]
  norm_num

/-- With named cycles on the line and plane, the embedded cap table needs only
the indicated cohomology comparison and evaluation on one explicit triangle. -/
theorem named_embedded_caps {φ : Simplex 2 (HSpace 2) → ℚ} (hφ : IsTwoCocycleOn projectorPlane φ)
    (hadd : quadraticPullbackAdditive φ) (hdegree : normalizeTwo φ lineSimplex = 1) :
    let L := capFourHomology _ (embeddedCochain φ φ) (embedded_closed hφ hφ)
    L (rowClass namedPlaneCycle) = leftCurve explicitLineCycle ∧
      L (middleClass explicitLineCycle) = leftCurve explicitLineCycle + rightCurve explicitLineCycle ∧
      L (columnClass namedPlaneCycle) = rightCurve explicitLineCycle :=
  embedded_cap_three hφ namedPlaneCycle explicitLineCycle (named_plane_cap hφ hadd hdegree)
    ((explicitLineCycle_value φ).trans hdegree)

theorem named_surfaces_span
    (comparison : (productCellIndices 4 → ℚ) →ₗ[ℚ] FourHomology segreFourfold)
    (onto : Function.Surjective comparison)
    {φ : Simplex 2 (HSpace 2) → ℚ} (hφ : IsTwoCocycleOn projectorPlane φ)
    (hadd : quadraticPullbackAdditive φ) (hdegree : normalizeTwo φ lineSimplex = 1) :
    Submodule.span ℚ (Set.range ![rowClass namedPlaneCycle,middleClass explicitLineCycle,
      columnClass namedPlaneCycle]) = ⊤ :=
  spanning_of_cellular_surjection comparison onto hφ namedPlaneCycle (named_plane_cap hφ hadd hdegree) hdegree

end OMA.SegreAssembly
