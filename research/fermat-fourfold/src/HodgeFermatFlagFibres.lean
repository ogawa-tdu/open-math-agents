import HodgeFermatFlagFibresJoin
import HodgeFermatFlagFibresCharts
import Hatcher.Singular.DisjointPuncturedPair
import Hatcher.Singular.SigmaRelativeHomology
import Hatcher.Singular.ContractibleSubspaceRelative
import Hatcher.Euclidean.LocalHomology
import Mathlib.Algebra.Category.ModuleCat.AB

/-! # Lower singular homology of the affine Fermat strata

Interior chambers give disjoint Euclidean neighborhoods of the punctures.
Their local homology vanishes away from the chamber dimension. Excision and
the punctured-join contraction transfer this vanishing to the actual fiber.
-/

namespace OMA.FermatFourfold.AffineSkeleton.PuncturedJoin
open CategoryTheory CategoryTheory.Limits Hatcher.Relative OMA.SingularComparison
noncomputable section

private abbrev Ind (m : ℕ) := Fin (m + 2) → Fin 2
private abbrev window {m : ℕ} (b : Ind m) := openChamber (outerLabels b)
private abbrev localPair {m : ℕ} (b : Ind m) := puncturedPair (TopCat.of (window b))
  ⟨outerBarycentre b,outerBarycentre_mem_openChamber b⟩

private theorem local_zero (m j : ℕ) (hne : j ≠ m+1) (b : Ind m) :
    IsZero ((homologyFunctor coeff j).obj (localPair b)) := by
  let e := (positiveWeightsEquiv (outerLabels b)).trans chamberCoordinateEquiv
  let x : window b := ⟨outerBarycentre b,outerBarycentre_mem_openChamber b⟩
  let p := e x
  let f := localHomologyOpenNeighborhoodMap (X := TopCat.of (Fin (m+1) → ℝ)) p.val
    (chamberCoordinates (m+1)) p.property coeff j
  let _ : IsIso f := localHomologyOpenNeighborhoodMap_isIso_of_t1 _ _ _ chamberCoordinates_open coeff j
  let q := (EuclideanSpace.equiv (Fin (m+1)) ℝ).symm.toHomeomorph
  exact ((Hatcher.Euclidean.localHomology coeff m (q p.val)).2 j hne).of_iso
    (puncturedPairHomologyIso (X := TopCat.of (window b)) (Y := TopCat.of (chamberCoordinates (m+1)))
      e (x := x) rfl coeff j ≪≫ asIso f ≪≫
    puncturedPairHomologyIso (X := TopCat.of (Fin (m+1) → ℝ))
      (Y := TopCat.of (EuclideanSpace ℝ (Fin (m+1)))) q (x := p.val) rfl coeff j)

private theorem disjoint_windows (m : ℕ) : Pairwise (Function.onFun Disjoint (@window m)) := by
  intro b c h
  apply openChamber_disjoint
  intro he
  apply h
  apply outerBarycentre_injective
  exact congrArg (fun a => glue (a,baryWeights)) he

/-- In the join of `m+2` triples of points, reduced rational homology vanishes
outside degree `m+1`. -/
theorem reduced_skeleton_isZero (m j : ℕ) (hne : j ≠ m+1) :
    IsZero ((Hatcher.Reduced.homologyFunctor coeff j).obj (TopCat.of (skeleton (m+2)))) := by
  let X := TopCat.of (skeleton (m+2))
  let W := ⋃ b : Ind m, window b
  let H := homologyFunctor coeff j
  have hW : IsOpen W := isOpen_iUnion fun _ => openChamber_open _
  have hsubset : punctures ⊆ W := by
    rintro _ ⟨b,rfl⟩
    exact Set.mem_iUnion.mpr ⟨b,outerBarycentre_mem_openChamber b⟩
  let f := deletedPairOpenNeighborhoodMap (X := X) punctures W coeff j
  have hfi : IsIso f := deletedPairOpenNeighborhoodMap_isIso_of_finite (X := X) _ _
    (Set.finite_range _) hW hsubset coeff j
  let exc : H.obj (sigmaPair (@localPair m)) ≅ H.obj (deletedPair X punctures) :=
    H.mapIso (sigmaPuncturedPairIsoDeletedUnion (@window m) (disjoint_windows m)
       (fun _ => openChamber_open _) outerBarycentre outerBarycentre_mem_openChamber) ≪≫ @asIso _ _ _ _ f hfi
  let Z := fun b : Ind m => H.obj (localPair b)
  have hz : IsZero (∐ Z) := by
    apply (IsZero.iff_id_eq_zero (∐ Z)).mpr
    apply Sigma.hom_ext
    intro b
    exact (local_zero m j hne b).eq_of_src _ _
  let _ : ContractibleSpace (deletedPair X punctures).snd := punctureComplement_contractible (m+1)
  exact hz.of_iso (contractibleSubspaceHomologyIso (deletedPair X punctures) coeff j ≪≫ exc.symm ≪≫
      (relativeHomologySigmaPairIso (@localPair m) coeff j).symm)

/-- The affine cubic in four coordinates has no rational degree-two singular homology. -/
theorem fibreFour_two_zero : IsZero ((standard (Fibre 4)).homology 2) := by
  exact (reduced_skeleton_isZero 2 2 (by decide)).of_iso
    (Hatcher.Singular.homologyIsoOfHomotopyEquiv (fibreHomotopyEquiv 4) coeff 2 ≪≫
      ((Hatcher.Reduced.homologyIsoOfPositiveDegree coeff 2 (by decide)).app _).symm)

/-- A chosen point splits zeroth homology, whose reduced summand vanishes. -/
def fibreThree_zero_equiv : (standard (Fibre 3)).homology 0 ≅ coeff := by
  let X := TopCat.of (skeleton 3)
  let z : X := (CentralDeformation.central (m := 2)).val
  let A := (Hatcher.Reduced.homologyFunctor coeff 0).obj X
  have hA : IsZero A := reduced_skeleton_isZero 1 0 (by decide)
  let e : A ⊞ coeff ≅ coeff := {
    hom := biprod.snd
    inv := biprod.inr
    hom_inv_id := by
      apply biprod.hom_ext
      · exact hA.eq_of_tgt _ _
      · simp
    inv_hom_id := by simp }
  exact Hatcher.Singular.homologyIsoOfHomotopyEquiv (fibreHomotopyEquiv 3) coeff 0 ≪≫
    Hatcher.Reduced.homologyZeroIso coeff X z ≪≫ e

end
end OMA.FermatFourfold.AffineSkeleton.PuncturedJoin
