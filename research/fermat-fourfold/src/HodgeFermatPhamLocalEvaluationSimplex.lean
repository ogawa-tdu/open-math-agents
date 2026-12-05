import HodgeFermatPhamLocalEvaluationStar
import HodgeFermatPhamStarCalibration

/-! Evaluation of the first ordered Pham cycle in ordinary coordinates on
the complex normal space of the first Yang–Yu plane. -/
namespace OMA.FermatFourfold.Pham.LocalEvaluation
open AlgebraicTopology CategoryTheory OMA.S_wp_hodge_conjecture StandardPlane
noncomputable section

/-- The centered positive simplex, with real axes read in the order
`(Re z₁, Im z₁, Re z₂, Im z₂)`, as a local homology class of `ℂ²`. -/
def packedSimplex : H.obj slicePair :=
  H.map packPair (LocalChains.ofCycle (Set.subset_univ _) LocalChamber.centeredCycle)

theorem packedStar_eq_packedSimplex : packedStar = packedSimplex :=
  congrArg (H.map packPair) LocalChamber.star_class_at_centered_simplex

/-- The geometric intersection number is exactly the coefficient of the
positive real simplex in the local class normalized by the projective plane. -/
theorem packedSimplex_value :
    packedSimplex = (yangYuPlane 0).intersectionFunctional (dsOrderedClass false) •
      complexSliceGenerator := by
  apply (ModuleCat.mono_iff_injective (H.map chartPair)).mp inferInstance
  rw [← packedStar_eq_packedSimplex,← project_upper_eq_packedStar,project_upperNormalClass,
    map_smul,chartPair_generator]

theorem ds_first_intersection_iff_centered_simplex :
    (yangYuPlane 0).intersectionFunctional (dsOrderedClass false) = 1 ↔
      packedSimplex = complexSliceGenerator := by
  rw [ds_first_intersection_iff_packedStar,packedStar_eq_packedSimplex]

end
end OMA.FermatFourfold.Pham.LocalEvaluation
