import HodgeFermatPhamLocalEvaluationSimplex
import HodgeFermatPhamPlaneCentered

/-! The projective-plane branch and the positive normal simplex as relative
classes in the same copy of the punctured projective plane. -/
namespace OMA.FermatFourfold.Pham.PlaneCalibration
open AlgebraicTopology CategoryTheory OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles
open OMA.SegreGeometry OMA.SegreProducts OMA.SegreSkeleton StandardPlane LocalEvaluation
noncomputable section

private abbrev R4 := Fin 4 → ℝ
private abbrev puncture := ({affineVertex 0}ᶜ : Set projectorPlane)
private abbrev localPair := LocalChains.pair (Set.subset_univ puncture)

def referenceModel : Simplex 4 projectorPlane := recenter.comp (referenceSimplex true true 0)

def simplexModel : Simplex 4 projectorPlane :=
  let r : C(BarySimplex 4,(Set.univ : Set R4)) :=
    ⟨fun t => ⟨LocalChamber.recentered parameter t,Set.mem_univ _⟩,
      (LocalChamber.recentered parameter).continuous.subtype_mk _⟩
  affineVertex.comp ((TopPair.Hom.fst packPair).hom.comp r)

private def intoVertex : localPair ⟶ vertexPair := by
  let f : C((Set.univ : Set projectorPlane),projectorPlane) := ⟨Subtype.val,continuous_subtype_val⟩
  let g : C(puncture,PlaneLocalClass.punctured) :=
    ⟨fun p => ⟨p.val.val,p.val.property,fun he =>
      p.property (Subtype.ext (he.trans ((affineVertex_eq_iff 0).mpr rfl).symm))⟩,
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  exact TopPair.ofHom (TopCat.ofHom f) (TopCat.ofHom g) (by rfl)

private theorem branch_value (hf : Set.MapsTo referenceModel LocalChamber.faces puncture) :
    H.map intoVertex (LocalChains.ofCycle (Set.subset_univ _)
      (LocalChamber.simplexCycle referenceModel hf)) = vertexGenerator := by
  rw [← centeredRelative_generator]
  apply LocalChains.ofCycle_natural
  let f : C((Set.univ : Set projectorPlane),projectorPlane) := (TopPair.Hom.fst intoVertex).hom
  change Finsupp.single centeredReference 1 = moveChain f 4 (Finsupp.single referenceModel 1)
  rw [moveChain_single_on f referenceModel (fun _ => Set.mem_univ _)]
  rfl

theorem parameter_interior : LocalChamber.Interior parameter := by
  intro i
  fin_cases i <;> norm_num [parameter]

theorem referenceModel_at_vertex (t : BarySimplex 4) :
    referenceModel t = affineVertex 0 ↔ t = parameter := by
  have hz := (affineVertex_eq_iff 0).mpr rfl
  constructor
  · intro he
    have h := (recenter_vertex_iff _).mp ((congrArg Subtype.val he).trans hz)
    exact ((referenceSimplex_fiber _ _ _ t).mp h).2.2.2
  · intro he
    apply Subtype.ext
    exact ((recenter_vertex_iff _).mpr ((referenceSimplex_fiber _ _ _ t).mpr
      ⟨rfl,rfl,rfl,he⟩)).trans hz.symm

theorem simplexModel_at_vertex (t : BarySimplex 4) :
    simplexModel t = affineVertex 0 ↔ t = parameter := by
  let u := LocalChamber.recentered parameter t
  change affineVertex (packAxes u) = affineVertex 0 ↔ _
  constructor
  · intro he
    have hp := (affineVertex_eq_iff _).mp ((congrArg Subtype.val he).trans ((affineVertex_eq_iff 0).mpr rfl))
    apply (LocalChamber.recentered_eq_zero _ _).mp
    change u = 0
    funext i
    fin_cases i
    exacts [congrArg Complex.re (congrFun hp 0),congrArg Complex.im (congrFun hp 0),
      congrArg Complex.re (congrFun hp 1),congrArg Complex.im (congrFun hp 1)]
  · intro he
    have hu : u = 0 := (LocalChamber.recentered_eq_zero _ _).mpr he
    rw [hu]
    apply congrArg affineVertex
    funext i
    fin_cases i <;> rfl

private theorem model_boundary {f : Simplex 4 projectorPlane}
    (h : ∀ t, f t = affineVertex 0 ↔ t = parameter) :
    Set.MapsTo f LocalChamber.faces puncture := by
  rintro t ⟨i,hi⟩ he
  exact (parameter_interior i).ne' ((h t).mp he ▸ hi)

theorem referenceModel_boundary : Set.MapsTo referenceModel LocalChamber.faces puncture :=
  model_boundary referenceModel_at_vertex

theorem simplexModel_boundary : Set.MapsTo simplexModel LocalChamber.faces puncture :=
  model_boundary simplexModel_at_vertex

private theorem simplex_value (hg : Set.MapsTo simplexModel LocalChamber.faces puncture) :
    H.map intoVertex (LocalChains.ofCycle (Set.subset_univ _)
      (LocalChamber.simplexCycle simplexModel hg)) = H.map chartPair packedSimplex := by
  have eqc := LocalChamber.centeredSimplexClass_at parameter LocalChamber.calibrationParameter
    parameter_interior (by intro i; change (0 : ℝ) < 1/5; norm_num)
  let a := LocalChains.ofCycle (Set.subset_univ _) (LocalChamber.centeredAt parameter parameter_interior)
  have e : H.map intoVertex (LocalChains.ofCycle (Set.subset_univ _)
      (LocalChamber.simplexCycle simplexModel hg)) = H.map (packPair ≫ chartPair) a := by
    apply LocalChains.ofCycle_maps_eq
    let f : C((Set.univ : Set projectorPlane),projectorPlane) := (TopPair.Hom.fst intoVertex).hom
    let g : C((Set.univ : Set R4),projectorPlane) := (TopPair.Hom.fst (packPair ≫ chartPair)).hom
    change moveChain f 4 (Finsupp.single simplexModel 1) =
      moveChain g 4 (Finsupp.single (LocalChamber.recentered parameter) 1)
    rw [moveChain_single_on f simplexModel (fun _ => Set.mem_univ _),
      moveChain_single_on g (LocalChamber.recentered parameter) (fun _ => Set.mem_univ _)]
    rfl
  change a = LocalChains.ofCycle (Set.subset_univ _) LocalChamber.centeredCycle at eqc
  rw [e,Functor.map_comp,eqc]
  rfl

/-- A boundary-preserving comparison of the two concrete projective
simplices computes the first ordered Pham intersection number. -/
theorem ds_first_intersection_of_models
    (hf : Set.MapsTo referenceModel LocalChamber.faces puncture)
    (hg : Set.MapsTo simplexModel LocalChamber.faces puncture)
    (he : LocalChains.ofCycle (Set.subset_univ _) (LocalChamber.simplexCycle referenceModel hf) =
      LocalChains.ofCycle (Set.subset_univ _) (LocalChamber.simplexCycle simplexModel hg)) :
    (yangYuPlane 0).intersectionFunctional (dsOrderedClass false) = 1 := by
  apply ds_first_intersection_iff_centered_simplex.mpr
  apply (ModuleCat.mono_iff_injective (H.map chartPair)).mp inferInstance
  rw [chartPair_generator,← simplex_value hg,← he,branch_value]

end
end OMA.FermatFourfold.Pham.PlaneCalibration
