import HodgeQuadraticBridge

namespace OMA.SegreAssembly
open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles OMA.SegreGeometry OMA.ProjectorCells
open OMA.ProjectiveLineCycle OMA.SegreQuadratic OMA.SegreChains OMA.SegreProducts

/-- Index by the dimension in the first factor: (0,2), (1,1), (2,0). -/
def middleCellOrder : Fin 3 ≃ productCellIndices 4 where
  toFun := ![⟨(0,2),rfl⟩,⟨(1,1),rfl⟩,⟨(2,0),rfl⟩]
  invFun := fun ij => ij.val.1
  left_inv := by decide
  right_inv := by decide

noncomputable def surfaceFamily : Fin 3 → FourHomology segreFourfold :=
  ![rowClass namedPlaneCycle, middleClass explicitLineCycle, columnClass namedPlaneCycle]

/-- A concrete map on four-cell coefficients given by the three named surface cycles. -/
noncomputable def cellSurfaceMap : (productCellIndices 4 → ℚ) →ₗ[ℚ] FourHomology segreFourfold where
  toFun a := ∑ i, a (middleCellOrder i) • surfaceFamily i
  map_add' a b := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' r a := by simp [Finset.smul_sum,smul_smul]

theorem cellSurfaceMap_basis (i : Fin 3) :
    cellSurfaceMap (Pi.single (middleCellOrder i) 1) = surfaceFamily i := by
  classical
  change ∑ j, ((Pi.single (middleCellOrder i) 1 : productCellIndices 4 → ℚ)
    (middleCellOrder j)) • surfaceFamily j = _
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ h
    rw [Pi.single_eq_of_ne (fun e => h (middleCellOrder.injective e)),zero_smul]
  · simp

theorem cellSurfaceMap_range :
    LinearMap.range cellSurfaceMap = Submodule.span ℚ (Set.range surfaceFamily) := by
  apply le_antisymm
  · rintro x ⟨a,rfl⟩
    exact (Submodule.mem_span_range_iff_exists_fun ℚ).mpr ⟨fun i => a (middleCellOrder i),rfl⟩
  · apply Submodule.span_le.mpr
    rintro x ⟨i,rfl⟩
    exact ⟨_,cellSurfaceMap_basis i⟩

theorem cellSurfaceMap_injective_of_independent (h : LinearIndependent ℚ surfaceFamily) :
    Function.Injective cellSurfaceMap := by
  apply (LinearMap.ker_eq_bot).mp
  apply le_antisymm _ bot_le
  intro a ha
  have hz := Fintype.linearIndependent_iff.mp h (fun i => a (middleCellOrder i)) ha
  change a = 0
  funext ij
  simpa using hz (middleCellOrder.symm ij)

/-- If the relative computation gives any three-generator upper bound, the fixed
map sending these cell indices to the named surfaces is itself surjective. -/
theorem cellSurfaceMap_onto_of_upper (h : LinearIndependent ℚ surfaceFamily)
    (f : (productCellIndices 4 → ℚ) →ₗ[ℚ] FourHomology segreFourfold)
    (hf : Function.Surjective f) : Function.Surjective cellSurfaceMap := by
  let := Module.Finite.of_surjective f hf
  rw [← LinearMap.range_eq_top,cellSurfaceMap_range]
  apply Submodule.eq_top_of_finrank_eq
  apply le_antisymm (Submodule.finrank_le _)
  rw [finrank_span_eq_card h]
  have hr := LinearMap.finrank_range_le f
  rw [LinearMap.range_eq_top.mpr hf] at hr
  simpa [adjacent_cellular_ranks.2.1] using hr

end OMA.SegreAssembly
