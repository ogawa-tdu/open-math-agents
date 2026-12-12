import HodgeFermatIntegralPlaneDegree
import HodgeFermatTransverseIntersection
import HodgeFermatPlanePurity

/-! Integral relative homology for the intersection with the standard plane.
The projection from its domain has a section given by the transverse plane. -/
namespace OMA.FermatFourfold.StandardPlane
open AlgebraicTopology CategoryTheory CategoryTheory.Limits Hatcher.Relative OMA.SkeletalSupport
open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles OMA.SegreGeometry OMA.SegreQuadratic
open OMA.IntegralChains OMA.IntegralSingular OMA.ProjectivePlaneDegree Pham
noncomputable section

private abbrev Q := standard.carrier
private abbrev D := projectionDomain
private abbrev cp := projectorPlane
private abbrev normalPair := TopPair.ofSubsets (X := TopCat.of (HSpace 5))
  (Set.sdiff_subset : D \ Q ⊆ D)
private abbrev cubicPair := TopPair.ofSubsets (X := TopCat.of (HSpace 5))
  (Set.sdiff_subset : cubic \ Q ⊆ cubic)
abbrev planePointPair := TopPair.ofSubsets (X := TopCat.of (HSpace 2))
  (Set.sdiff_subset : PlaneLocalClass.punctured ⊆ cp)
private abbrev H := homologyFunctor Zcoeff 4
abbrev toRelative (P : TopPair.{0}) : (standardZ P.fst).homology 4 ⟶ (homologyFunctor Zcoeff 4).obj P := HomologicalComplex.homologyMap ((chainComplexFunctorπ Zcoeff).app P) 4

private def restore : normalPair ⟶ cubicPair := IntersectionComparison.pairInclusion
  Set.sdiff_subset Set.sdiff_subset Set.sdiff_subset (fun _ h => ⟨h.1.1,h.2⟩)

private theorem restore_iso : IsIso (H.map restore) := by
  apply IntersectionComparison.supported_restriction_isoWith cubic Q residual Zcoeff
    (planeCarrier_closed _) residual_closed
  · rw [show Q ∩ residual = StandardPlaneNormal.removedLine from residual_meets_standard]
    exact CubicLinePurity.removedLine_vanishingWith _ 3 (by decide) (by decide)
  · rw [show Q ∩ residual = StandardPlaneNormal.removedLine from residual_meets_standard]
    exact CubicLinePurity.removedLine_vanishingWith _ 4 (by decide) (by decide)

private def normalRelativeIso : H.obj normalPair ≅ Zcoeff :=
  @asIso _ _ _ _ (H.map restore) restore_iso ≪≫ StandardPlaneNormal.cubicPlaneRelativeIsoWith Zcoeff

private def projectionPairMap : normalPair ⟶ planePointPair := by
  let j := ContinuousMap.inclusion (Set.sdiff_subset : D \ Q ⊆ D)
  let g : C(↥(D \ Q), PlaneLocalClass.punctured) := {
    toFun := fun x => ⟨(normalProjection (j x)).val,(normalProjection (j x)).property,
      fun h => x.property.2 ((normalProjection_vertex_iff (j x)).mp h)⟩
    continuous_toFun := (continuous_subtype_val.comp (normalProjection.continuous.comp j.continuous)).subtype_mk _ }
  exact TopPair.ofHom (TopCat.ofHom normalProjection) (TopCat.ofHom g) (by rfl)

private theorem relative_natural {P T : TopPair.{0}} (f : P ⟶ T) (x : (standardZ P.fst).homology 4) :
    H.map f (toRelative P x) = toRelative T (integralFourMap (TopPair.Hom.fst f).hom x) := by
  let F := HomologicalComplex.homologyFunctor AddCommGrpCat (ComplexShape.down ℕ) 4
  have h := congrArg F.map ((chainComplexFunctorπ Zcoeff).naturality f)
  simp only [Functor.map_comp] at h
  exact (ConcreteCategory.congr_hom h x).symm

theorem integral_normalProjection_section (y : (standardZ cp).homology 4) :
    integralFourMap normalProjection (integralFourMap normalSection y) = y := by
  let F := (singularHomologyFunctor AddCommGrpCat 4).obj Zcoeff
  have h := F.map_comp (TopCat.ofHom normalSection) (TopCat.ofHom normalProjection)
  have he : TopCat.ofHom normalSection ≫ TopCat.ofHom normalProjection = 𝟙 (TopCat.of cp) :=
    TopCat.ext (fun x => DFunLike.congr_fun normalProjection_section x)
  rw [he,F.map_id] at h
  exact (ConcreteCategory.congr_hom h y).symm

private def fundamentalDegree (y : (standardZ cp).homology 4) : ℚ :=
  hyperplaneSquareDegree (integralToSupported cp y)

private theorem exists_nonzero_degree : ∃ y, fundamentalDegree y ≠ 0 := by
  let e := fourHomologyOfHomeomorph (X := (Set.univ : Set cp)) (Y := cp) (Homeomorph.Set.univ cp)
  let p := fourCycleClass cp namedPlaneCycle
  obtain ⟨n,hn,z,hz⟩ := clear_class (e.symm p)
  refine ⟨integralHomologyEquiv cp z,?_⟩
  change hyperplaneSquareDegree (e (ratClass ((integralHomologyEquiv cp).symm ((integralHomologyEquiv cp) z)))) ≠ 0
  rw [AddEquiv.symm_apply_apply,hz,map_smul,LinearEquiv.apply_symm_apply,map_smul,
    hyperplaneSquareDegree_named,smul_eq_mul,mul_one]
  exact_mod_cast hn

private theorem point_nontorsion : ∃ y : (standardZ cp).homology 4,
    ∀ n : ℤ, n • toRelative planePointPair y = 0 → n = 0 := by
  obtain ⟨y,hy⟩ := exists_nonzero_degree
  refine ⟨y,fun n hn => ?_⟩
  let ex := pairSequence_exact planePointPair Zcoeff 4 3 rfl
  let S := (pairSequence planePointPair Zcoeff 4 3 rfl).sc ex.toIsComplex 0
  have hn' : S.g (n • y) = 0 := (map_zsmul (toRelative planePointPair).hom n y).trans hn
  obtain ⟨(u : (standardZ PlaneLocalClass.punctured).homology 4),hu⟩ := S.ab_exact_iff.mp (ex.exact 0) _ hn'
  let inc := ContinuousMap.inclusion (Set.sdiff_subset : PlaneLocalClass.punctured ⊆ cp)
  change integralFourMap inc u = n • y at hu
  have h := integralToSupported_natural inc u
  rw [hu, map_zsmul, show moveFourHomology inc _ = _ from moveFourHomology_inclusion _ _,PlaneLocalClass.include_punctured_zero] at h
  have hz := congrArg hyperplaneSquareDegree h
  rw [map_zsmul,map_zero] at hz
  change (n : ℚ) * fundamentalDegree y = 0 at hz
  exact_mod_cast (mul_eq_zero.mp hz).resolve_right hy

private theorem normalProjection_injective : Function.Injective (H.map projectionPairMap) := by
  let e := normalRelativeIso.addCommGroupIsoToAddEquiv.trans (AddEquiv.ulift : ULift ℤ ≃+ ℤ)
  let v := e.symm 1
  have coord (w : H.obj normalPair) : w = e w • v := by
    apply e.injective
    simp [v]
  obtain ⟨y,hy⟩ := point_nontorsion
  let s := toRelative normalPair (integralFourMap normalSection y)
  have hs : H.map projectionPairMap s = toRelative planePointPair y :=
    (relative_natural projectionPairMap _).trans (congrArg (toRelative planePointPair) (integral_normalProjection_section y))
  apply (injective_iff_map_eq_zero (H.map projectionPairMap).hom).mpr
  intro w hw
  have hw' : e w • H.map projectionPairMap v = 0 := by
    rw [← map_zsmul,← coord w]
    exact hw
  have hzero : e w = 0 := by
    apply hy
    rw [← hs,coord s,map_zsmul,smul_comm,hw',smul_zero]
  exact e.injective (hzero.trans (map_zero _).symm)

/-- Every integral cubic four-class agrees locally along the standard plane
with a class in the projection domain, represented there by the transverse section. -/
theorem normal_section_lifts (surj : Function.Surjective (toRelative planePointPair))
    (x : (standardZ cubic).homology 4) : ∃ y : (standardZ cp).homology 4,
    toRelative cubicPair (integralFourMap (ContinuousMap.inclusion (Set.sdiff_subset : D ⊆ cubic))
      (integralFourMap normalSection y)) = toRelative cubicPair x := by
  let _ := restore_iso
  obtain ⟨u,hu⟩ := (AddCommGrpCat.epi_iff_surjective (H.map restore)).mp inferInstance (toRelative cubicPair x)
  obtain ⟨y,hy⟩ := surj (H.map projectionPairMap u)
  have he : toRelative normalPair (integralFourMap normalSection y) = u := by
    apply normalProjection_injective
    exact (relative_natural projectionPairMap _).trans ((congrArg (toRelative planePointPair) (integral_normalProjection_section y)).trans hy)
  refine ⟨y,?_⟩
  exact (relative_natural restore _).symm.trans ((congrArg (H.map restore) he).trans hu)

end
end OMA.FermatFourfold.StandardPlane
