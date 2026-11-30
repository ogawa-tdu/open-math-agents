import HodgeSparseCellBridge
import Hatcher.Singular.PointedWedgeHomology

namespace OMA.SegreAssembly
open OMA.HodgeFourCycles OMA.SegreGeometry OMA.ProjectorCells
open OMA.S_wp_hodge_conjecture OMA.IntegralChains OMA.IntegralSingular OMA.SegreSkeleton
open CategoryTheory Topology

/-- The integral cellular comparison supplies the actual cell-indexed basis required
by the rationalization bridge. Sphere generators use one orientation per dimension. -/
theorem integral_sparse_comparison : SparseIntegralComparison := by
  intro T _ _ X _ hs
  obtain ⟨_, _, e, _⟩ := Hatcher.ClassicalCW.homologyCellBasisOfSparseCells X hs 4
  exact ⟨e⟩

/-- The free abelian group on the three four-cells is integrally isomorphic to
degree-four homology computed with the integral singular chains on this carrier. -/
noncomputable def integralSegreCellBasis :
    (productCellIndices 4 →₀ ℤ) ≃+ intH4 segreFourfold := by
  let _ := segreCW
  let e := (integral_sparse_comparison _ segreFourfold segreCW_sparse).some
  exact e.addCommGroupIsoToAddEquiv.trans (integralHomologyEquiv segreFourfold).symm

theorem cellSurfaceMap_surjective : Function.Surjective cellSurfaceMap :=
  cellSurfaceMap_surjective_of_sparse_comparison integral_sparse_comparison

/-- The named surface classes span the entire official supported homology. -/
theorem three_surfaces_span_all :
    Submodule.span ℚ (Set.range surfaceFamily) = ⊤ := by
  rw [← cellSurfaceMap_range, LinearMap.range_eq_top]
  exact cellSurfaceMap_surjective

/-- Every rational four-cycle on the Segre fourfold is homologous, inside the
fourfold, to a cycle carried by the fixed union of the three surfaces. -/
theorem segre_four_cycle_support (v : fourCycles segreFourfold) :
    SmallSupport 8 2 surfaceUnion ∧ surfaceUnion ⊆ segreFourfold ∧
      ∃ a : Chain 4 (HSpace 8), ChainIn surfaceUnion a ∧ IsCycle a ∧
        ∃ b : Chain 5 (HSpace 8), ChainIn segreFourfold b ∧ boundary 4 b = v.val - a :=
  segre_support_from_cellular_surjection cellSurfaceMap cellSurfaceMap_surjective
    OMA.Chern.hyperplaneCochain_closed _ hyperplane_plane_cap OMA.Chern.hyperplaneCochain_normalized_line v

noncomputable def surfaceBasisEquiv :
    (productCellIndices 4 → ℚ) ≃ₗ[ℚ] FourHomology segreFourfold :=
  LinearEquiv.ofBijective cellSurfaceMap ⟨cellSurfaceMap_injective,cellSurfaceMap_surjective⟩

theorem fourth_betti_number : Module.finrank ℚ (FourHomology segreFourfold) = 3 := by
  rw [← surfaceBasisEquiv.finrank_eq, adjacent_cellular_ranks.2.1]

/-- Every degree-four class has unique row, middle and column coefficients. -/
theorem unique_surface_coordinates (x : FourHomology segreFourfold) :
    ∃! a : Fin 3 → ℚ, x =
      a 0 • surfaceFamily 0 + a 1 • surfaceFamily 1 + a 2 • surfaceFamily 2 := by
  have encode (a : Fin 3 → ℚ) :
      cellSurfaceMap (fun j => a (middleCellOrder.symm j)) =
        a 0 • surfaceFamily 0 + a 1 • surfaceFamily 1 + a 2 • surfaceFamily 2 := by
    simp [cellSurfaceMap, Fin.sum_univ_succ, add_assoc]
  obtain ⟨c,rfl⟩ := cellSurfaceMap_surjective x
  refine ⟨fun i => c (middleCellOrder i), ?_, ?_⟩
  · simpa using encode (fun i => c (middleCellOrder i))
  · intro a ha
    have h := cellSurfaceMap_injective (ha.trans (encode a).symm)
    funext i
    simpa using (congrFun h (middleCellOrder i)).symm

theorem full_primitive_kernel (x : FourHomology segreFourfold) :
    hyperplaneCap x = 0 ↔ ∃ t : ℚ, x = t • (surfaceFamily 0 - surfaceFamily 1 + surfaceFamily 2) :=
  primitive_of_sparse_comparison integral_sparse_comparison x

end OMA.SegreAssembly
