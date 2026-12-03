import HodgeFermatGeometricDegree
import HodgeFermatIntegralNaturality
import HodgeFermatResidueOrbit

/-! A single Fermat plane accounts for all ambient integral fourth homology. -/
namespace OMA.FermatFourfold.Pham
open CategoryTheory AlgebraicTopology OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles
open OMA.IntegralSingular OMA.SkeletalSupport OMA.ProjectiveDegreeFour OMA.ProjectorCells
open OMA.SegreGeometry OMA.SegreQuadratic
noncomputable section

private abbrev H := (singularHomologyFunctor AddCommGrpCat 4).obj Zcoeff

/-- Map on fourth integral singular homology. -/
abbrev integralFourMap {S T : Type} [TopologicalSpace S] [TopologicalSpace T] (f : C(S,T)) :=
  HomologicalComplex.homologyMap (chainMapZ f) 4

private theorem integral_comp {S T U : Type} [TopologicalSpace S] [TopologicalSpace T]
    [TopologicalSpace U] (g : C(T,U)) (f : C(S,T)) (y : (standardZ S).homology 4) :
    integralFourMap g (integralFourMap f y) = integralFourMap (g.comp f) y :=
  (ConcreteCategory.congr_hom (H.map_comp (TopCat.ofHom f) (TopCat.ofHom g)) y).symm

/-- For each paired Fermat plane the entire ambient integral homology is
already reached by including the carrier of this particular plane. -/
theorem integral_plane_ambient_surjective (P : PlaneData) :
    Function.Surjective (integralFourMap
      (ContinuousMap.inclusion (P.carrier_subset_cubic.trans cubic_subset_projective))) := by
  let planeMap : C(projectorPlane, P.carrier) :=
    ⟨P.projectiveHomeomorph, P.projectiveHomeomorph.continuous⟩
  let inc := ContinuousMap.inclusion (P.carrier_subset_cubic.trans cubic_subset_projective)
  have he : inc.comp planeMap =
      projectiveMapOfInjection P.embedding.toLinearMap P.embedding_injective := by
    ext x : 1
    obtain ⟨_, u, hu, rfl⟩ := x
    apply Subtype.ext
    exact (P.projectiveHomeomorph_rep u hu).trans
      (projectiveMapOfInjection_rep _ _ _ hu rfl).symm
  obtain ⟨K⟩ := coordinateEmbedding_homotopic_standard P standardInclusion standardInclusion_projPt
  have hk : TopCat.Homotopy (TopCat.ofHom (projectiveMapOfInjection P.embedding.toLinearMap P.embedding_injective))
      (TopCat.ofHom standardInclusion) := P.homotopyToCoordinate.trans K
  have hhom := (hk.singularChainComplexFunctorObjMap Zcoeff).homologyMap_eq 4
  intro x
  obtain ⟨y,hy⟩ := standardInclusion_integral_surjective x
  refine ⟨integralFourMap planeMap y,?_⟩
  change integralFourMap inc (integralFourMap planeMap y) = x
  rw [integral_comp,he]
  exact (ConcreteCategory.congr_hom hhom y).trans hy

/-- Every ambient integral class lifts to the cubic via any one chosen plane. -/
theorem integral_ambient_lift_on_plane (P : PlaneData) (x : (standardZ (points 5)).homology 4) :
    ∃ u : (standardZ P.carrier).homology 4,
      integralFourMap (ContinuousMap.inclusion cubic_subset_projective)
        (integralFourMap (ContinuousMap.inclusion P.carrier_subset_cubic) u) = x := by
  obtain ⟨u,hu⟩ := integral_plane_ambient_surjective P x
  exact ⟨u,(integral_comp _ _ _).trans hu⟩

theorem period_push_from_plane (i : Fin 21) (y : FourHomology (yangYuPlane i).carrier) :
    mixedHomologyPeriod (moveFourHomology
      (ContinuousMap.inclusion (yangYuPlane i).carrier_subset_cubic) y) = 0 := by
  obtain ⟨q,rfl⟩ := (yangYuPlane i).planeCycle_generates y
  rw [map_smul, map_smul]
  refine (congrArg (fun t => q • mixedHomologyPeriod t)
    (moveFourHomology_inclusion (yangYuPlane i).carrier_subset_cubic
      (fourCycleClass _ (yangYuPlane i).planeCycle))).trans ?_
  change q • mixedHomologyPeriod (yangYuClass i) = 0
  rw [show mixedHomologyPeriod (yangYuClass i) = 0 from congrArg Prod.fst (orbitPeriod_yangYu i),
    smul_zero]

/-- Every ambient integral class lifts to the cubic with zero Griffiths
period. All lifts in this argument are carried by the same Yang–Yu plane. -/
theorem integral_ambient_period_zero_lift (x : (standardZ (points 5)).homology 4) :
    ∃ y : (standardZ cubic).homology 4,
      integralFourMap (ContinuousMap.inclusion cubic_subset_projective) y = x ∧
        mixedHomologyPeriod (integralToOfficial y) = 0 := by
  obtain ⟨u,hu⟩ := integral_ambient_lift_on_plane (yangYuPlane 0) x
  let f := ContinuousMap.inclusion (yangYuPlane 0).carrier_subset_cubic
  refine ⟨integralFourMap f u, hu, ?_⟩
  exact (congrArg mixedHomologyPeriod (integralToSupported_natural f u)).trans
    (period_push_from_plane 0 _)

end
end OMA.FermatFourfold.Pham
