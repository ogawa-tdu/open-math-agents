import HodgeFermatFlagBounds
import HodgeFermatInfinityPresentation
import HodgeFermatFlagThomComplex
import HodgeFermatFlagFibres

namespace OMA.FermatFourfold.Pham.Flag
open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles
noncomputable section

/-- Exactness at the degree kernel, combined with the independently determined
ten relations on the 32 generators, supplies the official dimension. -/
theorem official_presentation_of_infinity_rank (h : Module.finrank ℚ infinityHomology = 1) :
    Function.Surjective cycleMap ∧ LinearMap.ker cycleMap = normRelations ∧
    FiniteDimensional ℚ (FourHomology cubic) ∧ Module.finrank ℚ (FourHomology cubic) = 23 := by
  have covers : Function.Surjective cycleMap := by
    intro x
    obtain ⟨a,ha⟩ : x.val ∈ LinearMap.range (includeFourHomology Infinity.affineIncl) :=
      (affineImage_eq_degreeKernel_of_infinity h).symm ▸ x.property
    obtain ⟨v,rfl⟩ := Infinity.affineCycleMap_bijective.2 a
    exact ⟨v,Subtype.ext ((Infinity.affineCycleMap_compactify v).symm.trans ha)⟩
  exact ⟨covers,Infinity.compactification_kernel,official_betti_of_cycleMap covers Infinity.compactification_kernel⟩

end
end OMA.FermatFourfold.Pham.Flag

namespace OMA.FermatFourfold.Pham
open OMA.HodgeFourCycles OMA.SingularComparison AffineSkeleton
open CategoryTheory CategoryTheory.Limits
noncomputable section

/-- The only relative degree-four contribution in the coordinate flag is
the connected affine cubic surface with two complex normal coordinates. -/
theorem infinity_four_finrank : Module.finrank ℚ infinityHomology = 1 := by
  apply Flag.infinity_finrank_of_strata
  · exact PuncturedJoin.fibreFour_two_zero.of_iso (FlagThom.flatThom (Fibre 4) 1 2)
  · apply Flag.atMostOne_iso ((FlagThom.flatThom (Fibre 3) 2 0) ≪≫ PuncturedJoin.fibreThree_zero_equiv)
    exact ⟨inferInstance,le_of_eq (Module.finrank_self ℚ)⟩
  · exact FlagThom.flatThomBelow (Fibre 2) 3 4 (by decide)
  · exact FlagThom.flatThomBelow (Fibre 1) 4 4 (by decide)

/-- Rational Looijenga presentation in the official projective singular homology. -/
theorem official_pham_presentation :
    Function.Surjective cycleMap ∧ LinearMap.ker cycleMap = normRelations ∧
    FiniteDimensional ℚ (FourHomology cubic) ∧ Module.finrank ℚ (FourHomology cubic) = 23 :=
  Flag.official_presentation_of_infinity_rank infinity_four_finrank

theorem official_betti_four : Module.finrank ℚ (FourHomology cubic) = 23 :=
  official_pham_presentation.2.2.2

/-- The quotient of the affine Pham module identifies with the entire degree kernel. -/
def projectivePhamDegreeEquiv : ProjectiveModule ≃ₗ[ℚ] LinearMap.ker geometricDegree := by
  change (AffineModule ⧸ normRelations) ≃ₗ[ℚ] _
  rw [← official_pham_presentation.2.1]
  exact cycleMap.quotKerEquivOfSurjective official_pham_presentation.1

theorem degree_kernel_eq_pham_span :
    LinearMap.ker geometricDegree = Submodule.span ℚ (Set.range fun j => (translatedClass j).val) :=
  (affineImage_eq_degreeKernel_of_infinity infinity_four_finrank).symm.trans Infinity.affine_image_eq_span

theorem degree_kernel_finrank : Module.finrank ℚ (LinearMap.ker geometricDegree) = 22 := by
  rw [degree_kernel_eq_pham_span,Infinity.compactified_span_finrank]

end
end OMA.FermatFourfold.Pham
