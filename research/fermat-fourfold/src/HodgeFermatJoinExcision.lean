import HodgeFermatJoinExcisionCharts
import HodgeFermatPhamChart
import Hatcher.Singular.DisjointPuncturedPair
import Hatcher.Singular.SigmaRelativeHomology
import Hatcher.Euclidean.LocalHomology
import Hatcher.Singular.ContractibleSubspaceRelative
import Mathlib.Algebra.Category.ModuleCat.AB

/-! # The relative fourth homology at the 32 outer chamber barycentres -/

namespace OMA.FermatFourfold.AffineSkeleton

open CategoryTheory CategoryTheory.Limits Hatcher.Relative OMA.SingularComparison
open OMA.HodgeFourCycles

noncomputable section

private abbrev Ind := Fin 5 → Fin 2
private abbrev U (b : Ind) := openChamber (outerLabels b)
private abbrev X := TopCat.of (skeleton 5)
private abbrev H {C : Type*} [Category C] [Abelian C] [HasCoproducts.{0} C] (R : C) := Hatcher.Relative.homologyFunctor R 4
private abbrev pairAt (b : Ind) := puncturedPair (TopCat.of (U b))
  ⟨outerBarycentre b,outerBarycentre_mem_openChamber b⟩

variable {C : Type*} [Category C] [Abelian C] [HasCoproducts.{0} C]

private def localClassIso (R : C) (b : Ind) : (H R).obj (pairAt b) ≅ R := by
  let e := (positiveWeightsEquiv (outerLabels b)).trans chamberCoordinateEquiv
  let x : U b := ⟨outerBarycentre b,outerBarycentre_mem_openChamber b⟩
  let p := e x
  let f := localHomologyOpenNeighborhoodMap (X := TopCat.of (Fin 4 → ℝ)) p.val chamberCoordinates p.property R 4
  letI : IsIso f := localHomologyOpenNeighborhoodMap_isIso_of_t1 _ _ _ chamberCoordinates_open R 4
  let q := (EuclideanSpace.equiv (Fin 4) ℝ).symm.toHomeomorph
  exact puncturedPairHomologyIso (X := TopCat.of (U b)) (Y := TopCat.of chamberCoordinates)
      e (x := x) rfl R 4 ≪≫ asIso f ≪≫
    puncturedPairHomologyIso (X := TopCat.of (Fin 4 → ℝ))
      (Y := TopCat.of (EuclideanSpace ℝ (Fin 4))) q (x := p.val) rfl R 4 ≪≫
    (Hatcher.Euclidean.localHomology R 3 (q p.val)).1.some

private theorem disjoint_windows : Pairwise (Function.onFun Disjoint U) := by
  intro b c h
  apply openChamber_disjoint
  intro he
  apply h
  apply outerBarycentre_injective
  exact congrArg (fun a => glue (a,baryWeights)) he

private def excisionIso (R : C) : (H R).obj (sigmaPair pairAt) ≅ (H R).obj (deletedPair X punctures) := by
  let W := ⋃ b, U b
  have hW : IsOpen W := isOpen_iUnion fun b => openChamber_open _
  have hsubset : punctures ⊆ W := by
    rintro _ ⟨b,rfl⟩
    exact Set.mem_iUnion.mpr ⟨b,outerBarycentre_mem_openChamber b⟩
  let f := deletedPairOpenNeighborhoodMap (X := X) punctures W R 4
  have hfi : IsIso f := deletedPairOpenNeighborhoodMap_isIso_of_finite (X := X) _ _
    (Set.finite_range _) hW hsubset R 4
  exact (H R).mapIso (sigmaPuncturedPairIsoDeletedUnion U disjoint_windows (fun b => openChamber_open _)
    outerBarycentre outerBarycentre_mem_openChamber) ≪≫ @asIso _ _ _ _ f hfi

/-- Excision at the 32 outer chamber barycentres splits relative homology
as one copy of the coefficient object for each puncture. -/
def punctureRelativeIso (R : C) [AB4OfSize.{0} C] :
    (H R).obj (deletedPair X punctures) ≅ ∐ fun _ : Ind => R :=
  (excisionIso R).symm ≪≫ (relativeHomologySigmaPairIso pairAt R 4).symm ≪≫
    Sigma.mapIso (localClassIso R)

/-- Rational coordinates for the relative group at the 32 punctures. -/
def punctureRelativeEquiv : (H coeff).obj (deletedPair X punctures) ≃ₗ[ℚ] (Ind →₀ ℚ) := by
  let e : (∐ fun _ : Ind => coeff) ≅ ModuleCat.of ℚ (Ind →₀ ℚ) :=
    (colimit.isColimit _).coconePointUniqueUpToIso (ModuleCat.finsuppCoconeIsColimit ℚ ℚ Ind)
  exact (punctureRelativeIso coeff ≪≫ e).toLinearEquiv

/-- A contraction of the complement identifies absolute affine homology
with the local groups computed above. -/
def affinePunctureEquiv [hc : ContractibleSpace (puncturesᶜ : Set (skeleton 5))] :
    FourHomology Pham.lastChart ≃ₗ[ℚ] (Ind →₀ ℚ) := by
  letI : ContractibleSpace (deletedPair X punctures).snd := hc
  exact Pham.lastChartFourHomologyEquiv.trans (((Hatcher.Reduced.homologyIsoOfPositiveDegree coeff 4
    (by decide)).app X).symm.toLinearEquiv.trans
    ((contractibleSubspaceHomologyIso (deletedPair X punctures) coeff 4).toLinearEquiv.trans
      punctureRelativeEquiv))

end
end OMA.FermatFourfold.AffineSkeleton
