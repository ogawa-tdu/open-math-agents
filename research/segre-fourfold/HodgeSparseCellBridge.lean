import HodgeIntegralSingular
import HodgeSegreCWModel
import HodgeChernComparison

namespace OMA.SegreAssembly
open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles OMA.SegreGeometry OMA.ProjectorCells
open OMA.SegreSkeleton OMA.IntegralChains OMA.IntegralSingular
open CategoryTheory AlgebraicTopology Topology

/-- The degree-four consequence of the integral cellular comparison for a CW
complex with no adjacent occupied cell dimensions. The homology object here
uses the same functor and coefficient object as the standard sparse-cell theorem. -/
def SparseIntegralComparison : Prop :=
  ∀ (T : Type) [TopologicalSpace T] [T2Space T] (X : Set T) [CWComplex X],
    (∀ n : ℕ, ¬ (Nonempty (RelCWComplex.cell X n) ∧ Nonempty (RelCWComplex.cell X (n+1)))) →
    Nonempty (AddCommGrpCat.of (RelCWComplex.cell X 4 →₀ ℤ) ≅
      (((singularHomologyFunctor AddCommGrpCat.{0} 4).obj Zcoeff).obj (TopCat.of X)))

/-- All geometry and the change of coefficients are discharged for this
carrier. This input is solely a theorem about ordinary integral CW homology. -/
theorem cellSurfaceMap_surjective_of_sparse_comparison (external : SparseIntegralComparison) :
    Function.Surjective cellSurfaceMap := by
  let _ := segreCW
  obtain ⟨e⟩ := external _ segreFourfold segreCW_sparse
  let z : (productCellIndices 4 →₀ ℤ) ≃+ intH4 segreFourfold :=
    e.addCommGroupIsoToAddEquiv.trans (integralHomologyEquiv segreFourfold).symm
  obtain ⟨f,hf⟩ := supported_onto_of_integral_equiv segreFourfold z
  exact cellSurfaceMap_onto_of_upper named_surface_independent f hf

theorem primitive_of_sparse_comparison (external : SparseIntegralComparison)
    (x : FourHomology segreFourfold) :
    hyperplaneCap x = 0 ↔ ∃ t : ℚ, x = t • (surfaceFamily 0 - surfaceFamily 1 + surfaceFamily 2) :=
  primitive_in_cellular_image x (cellSurfaceMap_surjective_of_sparse_comparison external x)

end OMA.SegreAssembly
