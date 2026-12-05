import HodgeFermatPhamAnchorIntersection
import HodgeFermatIntegralIntersectionRelative

/-! Relative normal projection computes intersection with a Fermat plane.
The generator on the target is the localization of the normalized complex
projective plane. All maps act on the relative singular homology of pairs. -/
namespace OMA.FermatFourfold.Pham.LocalEvaluation
open AlgebraicTopology CategoryTheory CategoryTheory.Limits Hatcher.Relative
open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles OMA.SingularComparison
open OMA.SegreGeometry OMA.SegreQuadratic OMA.ProjectivePlaneDegree
open IntersectionComparison StandardPlane
noncomputable section

abbrev H := homologyFunctor coeff 4
abbrev normalPair := TopPair.ofSubsets (X := TopCat.of (HSpace 5))
  (Set.sdiff_subset : projectionDomain \ standard.carrier ⊆ projectionDomain)
abbrev cubicPair := TopPair.ofSubsets (X := TopCat.of (HSpace 5))
  (Set.sdiff_subset : cubic \ standard.carrier ⊆ cubic)
abbrev vertexPair := TopPair.ofSubsets (X := TopCat.of (HSpace 2))
  (Set.sdiff_subset : PlaneLocalClass.punctured ⊆ projectorPlane)

def restore : normalPair ⟶ cubicPair := pairInclusion Set.sdiff_subset Set.sdiff_subset
  Set.sdiff_subset (fun _ h => ⟨h.1.1,h.2⟩)

instance restore_isIso : IsIso (H.map restore) := by
  apply supported_restriction_isoWith cubic standard.carrier residual coeff
    (planeCarrier_closed _) residual_closed
  · rw [residual_meets_standard]
    exact CubicLinePurity.removedLine_vanishingWith _ 3 (by decide) (by decide)
  · rw [residual_meets_standard]
    exact CubicLinePurity.removedLine_vanishingWith _ 4 (by decide) (by decide)

/-- The completed normal projection is a map of pairs since precisely the test plane
inside the projection domain lies over the vertex. -/
def project : normalPair ⟶ vertexPair := by
  let j := ContinuousMap.inclusion (Set.sdiff_subset : projectionDomain \ standard.carrier ⊆ projectionDomain)
  let g : C(↥(projectionDomain \ standard.carrier), PlaneLocalClass.punctured) := {
    toFun := fun x => ⟨(normalProjection (j x)).val,(normalProjection (j x)).property,
      fun h => x.property.2 ((normalProjection_vertex_iff (j x)).mp h)⟩
    continuous_toFun := (continuous_subtype_val.comp (normalProjection.continuous.comp j.continuous)).subtype_mk _ }
  exact TopPair.ofHom (TopCat.ofHom normalProjection) (TopCat.ofHom g) (by rfl)

def vertexGenerator : H.obj vertexPair :=
  relativeClass Set.sdiff_subset (fourCycleClass projectorPlane namedPlaneCycle)

theorem vertexGenerator_ne_zero : vertexGenerator ≠ 0 :=
  fun hz => PlaneLocalClass.fundamental_not_in_punctured_range
    ((relativeClass_zero_iff _ _).mp hz)

/-- Normalize the auxiliary plane and localize the input along it, then
remove the residual locus by excision and project to the two normal coordinates. -/
def normalClass (P : PlaneData) : FourHomology cubic →ₗ[ℚ] H.obj vertexPair :=
  (H.map project).hom.comp ((asIso (H.map restore)).inv.hom.comp
    ((relativeClass (Set.sdiff_subset : cubic \ standard.carrier ⊆ cubic)).comp
      (moveFourHomology (PlaneTransport.normalizeCubic P))))

private abbrev refInDomain := moveFourHomology normalSection (fourCycleClass projectorPlane namedPlaneCycle)
private abbrev reference := includeFourHomology (Set.sdiff_subset : projectionDomain ⊆ cubic) refInDomain
private abbrev toCubic := relativeClass (Set.sdiff_subset : cubic \ standard.carrier ⊆ cubic)

private theorem reference_projection : moveFourHomology normalProjection refInDomain =
    fourCycleClass projectorPlane namedPlaneCycle := by
  rw [show moveFourHomology normalProjection refInDomain =
    moveFourHomology (normalProjection.comp normalSection) (fourCycleClass _ namedPlaneCycle) from
    moveFourHomology_comp _ _ _,normalProjection_section,moveFourHomology_id]

private theorem reference_intersection : intersection reference = 1 := by
  rw [intersection_on_domain]
  change hyperplaneSquareDegree (moveFourHomology normalProjection refInDomain) = 1
  rw [reference_projection,hyperplaneSquareDegree_named]

private theorem proj_natural (x : FourHomology projectionDomain) :
    H.map project (relativeClass Set.sdiff_subset x) =
      relativeClass (Set.sdiff_subset : PlaneLocalClass.punctured ⊆ projectorPlane)
        (moveFourHomology normalProjection x) := by
  let F := HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.down ℕ) 4
  have e := congrArg F.map ((chainComplexFunctorπ coeff).naturality project)
  simp only [Functor.map_comp] at e
  change _ = HomologicalComplex.homologyMap ((chainComplexFunctorπ coeff).app vertexPair) 4
    (supportedHomologyEquiv projectorPlane (moveFourHomology normalProjection x))
  rw [supportedHomologyEquiv_natural]
  exact (ConcreteCategory.congr_hom e (supportedHomologyEquiv projectionDomain x)).symm

private theorem intersection_zero_of_relative_zero (x : FourHomology cubic) (hx : toCubic x = 0) :
    intersection x = 0 := by
  obtain ⟨u,rfl⟩ := (relativeClass_zero_iff _ _).mp hx
  exact intersection_disjoint Set.sdiff_subset Set.disjoint_sdiff_left u

private theorem localized_reference (x : FourHomology cubic) :
    toCubic x = intersection x • toCubic reference := by
  let e : H.obj cubicPair ≃ₗ[ℚ] ℚ := StandardPlaneNormal.cubicPlaneRelativeIso.toLinearEquiv
  have hv : e (toCubic reference) ≠ 0 := by
    intro hv
    have hzero := intersection_zero_of_relative_zero reference
      (e.injective (hv.trans (map_zero e).symm))
    exact zero_ne_one (hzero.symm.trans reference_intersection)
  let k : ℚ := e (toCubic x) / e (toCubic reference)
  have hk : toCubic x = k • toCubic reference := by
    apply e.injective
    rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hv]
  have hz : toCubic (x - k • reference) = 0 := by rw [map_sub,map_smul,hk,sub_self]
  have he := intersection_zero_of_relative_zero _ hz
  rw [map_sub,map_smul,reference_intersection,smul_eq_mul,mul_one,sub_eq_zero] at he
  rwa [he]

/-- Exact normalization of the local degree for every absolute rational four-class. -/
theorem normalClass_eq_intersection (P : PlaneData) (x : FourHomology cubic) :
    normalClass P x = P.intersectionFunctional x • vertexGenerator := by
  let u := moveFourHomology (PlaneTransport.normalizeCubic P) x
  change (H.map project) ((asIso (H.map restore)).inv (toCubic u)) = intersection u • vertexGenerator
  rw [localized_reference u,map_smul,map_smul]
  congr 1
  have hs : H.map restore (relativeClass Set.sdiff_subset refInDomain) = toCubic reference :=
    relativeClass_inclusion _ _ _ _ refInDomain
  rw [← hs]
  have he (v : H.obj normalPair) : (asIso (H.map restore)).inv (H.map restore v) = v :=
    ConcreteCategory.congr_hom ((asIso (H.map restore)).hom_inv_id) v
  rw [he,proj_natural,reference_projection]
  rfl

theorem intersection_eq_iff (P : PlaneData) (x : FourHomology cubic) (k : ℚ) :
    P.intersectionFunctional x = k ↔ normalClass P x = k • vertexGenerator := by
  rw [normalClass_eq_intersection]
  exact ⟨fun e => e ▸ rfl, fun e => by
    have he : (P.intersectionFunctional x - k) • vertexGenerator = 0 := by rw [sub_smul,e,sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp he).resolve_right vertexGenerator_ne_zero)⟩

/-- A relative chain in the projection domain can be used directly to compute
the absolute functional once its restoration is the localized input class. -/
theorem intersection_eq_iff_project (P : PlaneData) (x : FourHomology cubic) (k : ℚ)
    (v : H.obj normalPair) (hv : H.map restore v =
      toCubic (moveFourHomology (PlaneTransport.normalizeCubic P) x)) :
    P.intersectionFunctional x = k ↔ H.map project v = k • vertexGenerator := by
  rw [intersection_eq_iff]
  change ((H.map project) ((asIso (H.map restore)).inv
    (toCubic (moveFourHomology (PlaneTransport.normalizeCubic P) x))) = _) ↔ _
  rw [← hv]
  rw [show (asIso (H.map restore)).inv (H.map restore v) = v from
    ConcreteCategory.congr_hom ((asIso (H.map restore)).hom_inv_id) v]

theorem ds_first_intersection_one_iff :
    (yangYuPlane 0).intersectionFunctional (dsOrderedClass false) = 1 ↔
      normalClass (yangYuPlane 0) (dsOrderedClass false) = vertexGenerator := by
  simpa using intersection_eq_iff (yangYuPlane 0) (dsOrderedClass false) 1

end
end OMA.FermatFourfold.Pham.LocalEvaluation
