import HodgeFermatPlaneIntersectionConstruction
import HodgeFermatIntegralPhamCycles
import HodgeFermatRelativeComparison

/-! Localization of integral degree-four classes at the first coordinate point of the plane. -/
namespace OMA.FermatFourfold.PlaneLocalClass
open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles OMA.SegreGeometry OMA.IntegralSingular
open OMA.ProjectorCells OMA.ProjectiveCW Topology CategoryTheory AlgebraicTopology Hatcher.Relative
noncomputable section

private theorem integral_line_three_zero : Subsingleton ((standardZ (points 1)).homology 3) := by
  let _ := projectiveCW 1
  have sparse (n : ℕ) : ¬ (Nonempty (RelCWComplex.cell (points 1) n) ∧
      Nonempty (RelCWComplex.cell (points 1) (n+1))) := by
    rintro ⟨⟨i⟩,⟨j⟩⟩
    have hi := (show cellIndices 1 n from i).property
    have hj := (show cellIndices 1 (n+1) from j).property
    omega
  obtain ⟨_,_,e,_⟩ := Hatcher.ClassicalCW.homologyCellBasisOfSparseCells (points 1) sparse 3
  let E : (cellIndices 1 3 →₀ ℤ) ≃+ (standardZ (points 1)).homology 3 := e.addCommGroupIsoToAddEquiv
  let _ : IsEmpty (cellIndices 1 3) := ⟨fun i => by have h := i.property; omega⟩
  exact E.symm.injective.subsingleton

theorem integral_punctured_three_zero : Subsingleton ((standardZ punctured).homology 3) := by
  obtain ⟨f,g,⟨h⟩⟩ := punctured_dominated_by_line
  let F := (singularHomologyFunctor AddCommGrpCat 3).obj Zcoeff
  have H : TopCat.Homotopy (𝟙 (TopCat.of punctured)) (TopCat.ofHom f ≫ TopCat.ofHom g) := h
  have e : F.map (𝟙 (TopCat.of punctured)) = F.map (TopCat.ofHom f ≫ TopCat.ofHom g) :=
    (H.singularChainComplexFunctorObjMap Zcoeff).homologyMap_eq 3
  rw [F.map_id,F.map_comp] at e
  constructor
  intro x y
  exact (ConcreteCategory.congr_hom e x).trans ((congrArg (F.map (TopCat.ofHom g))
    (@Subsingleton.elim _ integral_line_three_zero (F.map (TopCat.ofHom f) x) (F.map (TopCat.ofHom f) y))).trans
      (ConcreteCategory.congr_hom e y).symm)

/-- Absolute integral four-classes realize every local four-class at the vertex. -/
theorem integral_point_projection_surjective : Function.Surjective
    (HomologicalComplex.homologyMap ((chainComplexFunctorπ Zcoeff).app
      (TopPair.ofSubsets (X := TopCat.of (HSpace 2))
        (Set.sdiff_subset : punctured ⊆ projectorPlane))) 4) := by
  let P := TopPair.ofSubsets (X := TopCat.of (HSpace 2)) (Set.sdiff_subset : punctured ⊆ projectorPlane)
  let S := pairSequence P Zcoeff 4 3 rfl
  have hδ : S.map' 2 3 = 0 := by
    apply AddCommGrpCat.ext
    intro x
    exact @Subsingleton.elim _ integral_punctured_three_zero _ _
  exact (AddCommGrpCat.epi_iff_surjective (S.map' 1 2)).mp
    (((pairSequence_exact P Zcoeff 4 3 rfl).exact 1).epi_f hδ)

end
end OMA.FermatFourfold.PlaneLocalClass
