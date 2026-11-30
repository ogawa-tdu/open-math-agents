import HodgeChernLine
import HodgeLineBundlePullback
import HodgeLineBundleSegre
import HodgeCellularRelative
import HodgeCellularSurfaceMap

namespace OMA.SegreAssembly
open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles OMA.SegreGeometry OMA.ProjectorCells
open OMA.ProjectiveLineCycle OMA.SegreQuadratic OMA.SegreChains OMA.SegreProducts
open OMA.Chern OMA.HodgeLineBundle OMA.SegreSkeleton

theorem hyperplane_quadratic_pullback : quadraticPullbackAdditive hyperplaneCochain :=
  quadratic_chern_pullback planeFrameSystem

theorem hyperplane_plane_cap :
    capFourHomology _ hyperplaneCochain hyperplaneCochain_closed (fourCycleClass _ namedPlaneCycle) =
      twoCycleClass _ (widenLine explicitLineCycle) :=
  named_plane_cap hyperplaneCochain_closed hyperplane_quadratic_pullback hyperplaneCochain_normalized_line

/-- Cap with the obstruction cocycle of the ambient Segre line in nine coordinates. -/
noncomputable def hyperplaneCap : FourHomology segreFourfold →ₗ[ℚ] TwoHomology segreFourfold :=
  capFourHomology _ (chernCochain (segreFrameSystem planeFrameSystem)) (chernCochain_closed _)

theorem hyperplane_surface_caps :
    hyperplaneCap (surfaceFamily 0) = leftCurve explicitLineCycle ∧
    hyperplaneCap (surfaceFamily 1) = leftCurve explicitLineCycle + rightCurve explicitLineCycle ∧
    hyperplaneCap (surfaceFamily 2) = rightCurve explicitLineCycle := by
  unfold hyperplaneCap
  rw [segre_chern_cap]
  exact named_embedded_caps hyperplaneCochain_closed hyperplane_quadratic_pullback
    hyperplaneCochain_normalized_line

theorem named_surface_independent : LinearIndependent ℚ surfaceFamily :=
  three_surface_independent hyperplaneCochain_closed _ _ hyperplane_plane_cap
    (chern_value_line planeFrameSystem)

theorem cellSurfaceMap_injective : Function.Injective cellSurfaceMap :=
  cellSurfaceMap_injective_of_independent named_surface_independent

theorem cellSurfaceMap_image_dimension : Module.finrank ℚ (LinearMap.range cellSurfaceMap) = 3 := by
  rw [cellSurfaceMap_range,finrank_span_eq_card named_surface_independent]
  decide

/-- The alternating combination gives an actual nonzero primitive element of the
official degree-four homology, independently of any cellular upper bound. -/
theorem alternating_surface_primitive :
    surfaceFamily 0 - surfaceFamily 1 + surfaceFamily 2 ≠ 0 ∧
    hyperplaneCap (surfaceFamily 0 - surfaceFamily 1 + surfaceFamily 2) = 0 := by
  constructor
  · intro he
    have h := Fintype.linearIndependent_iff.mp named_surface_independent (![1,-1,1] : Fin 3 → ℚ)
      (by simpa [Fin.sum_univ_succ,sub_eq_add_neg,add_assoc] using he) 0
    exact one_ne_zero (show (1:ℚ) = 0 from h)
  · obtain ⟨a,b,c⟩ := hyperplane_surface_caps
    rw [map_add,map_sub,a,b,c]
    abel

theorem primitive_in_cellular_image (x : FourHomology segreFourfold)
    (hx : x ∈ LinearMap.range cellSurfaceMap) :
    hyperplaneCap x = 0 ↔ ∃ t : ℚ, x = t • (surfaceFamily 0 - surfaceFamily 1 + surfaceFamily 2) := by
  obtain ⟨hu,hv,hw⟩ := hyperplane_surface_caps
  obtain ⟨a, rfl⟩ := hx
  let A := a (middleCellOrder 0)
  let B := a (middleCellOrder 1)
  let C := a (middleCellOrder 2)
  have he : cellSurfaceMap a = A • surfaceFamily 0 + (B • surfaceFamily 1 + C • surfaceFamily 2) := by
    simp [cellSurfaceMap,Fin.sum_univ_succ,A,B,C]
  constructor
  · intro hz
    rw [he,map_add,map_add,map_smul,map_smul,map_smul,hu,hv,hw,smul_add] at hz
    have hr := ruling_independent hyperplaneCochain_closed explicitLineCycle (chern_value_line planeFrameSystem)
    have e : (A+B) • leftCurve explicitLineCycle + (B+C) • rightCurve explicitLineCycle = 0 := by
      simpa [add_smul,add_assoc] using hz
    have v := Fintype.linearIndependent_iff.mp hr (![A+B,B+C] : Fin 2 → ℚ)
      (by simpa [Fin.sum_univ_succ] using e)
    have h₀ : A+B = 0 := v 0
    have h₁ : B+C = 0 := v 1
    refine ⟨A,?_⟩
    rw [he,show C=A by linarith,show B = -A by linarith,smul_add,smul_sub,neg_smul]
    abel
  · rintro ⟨t,ht⟩
    rw [ht,map_smul,alternating_surface_primitive.2,smul_zero]

theorem cellSurfaceMap_surjective_of_relative
    [Subsingleton (RelH4 (step 0))] [Subsingleton (RelH4 (step 4))]
    [Subsingleton (RelH4 (step 6))]
    (cells : (productCellIndices 4 → ℚ) →ₗ[ℚ] RelH4 (step 2))
    (hcells : Function.Surjective cells) : Function.Surjective cellSurfaceMap := by
  obtain ⟨f,hf⟩ := cellular_surjection_of_relative cells hcells
  exact cellSurfaceMap_onto_of_upper named_surface_independent f hf

end OMA.SegreAssembly
