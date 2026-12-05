import HodgeFermatPhamCalibrationTransport
import HodgeFermatPhamLocalRaysReference
import HodgeFermatPhamRegularSimplex

/-! The first positive Pham–Yang–Yu intersection on the official four-homology. -/
namespace OMA.FermatFourfold.Pham.PlaneCalibration
open AlgebraicTopology CategoryTheory OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles
open OMA.SegreGeometry OMA.SegreQuadratic OMA.SegreQuadratic.SplitRoot
open LocalChamber LocalEvaluation StandardPlane
open scoped Topology
noncomputable section

private theorem offset_components (t : BarySimplex 4) :
    ![(referenceOffset t).1,(referenceOffset t).2] =
      packAxes (LocalChamber.recentered parameter t) := by
  funext i
  fin_cases i <;> apply Complex.ext <;>
    simp [referenceOffset,packAxes,LocalChamber.recentered,parameter,Complex.mul_re,Complex.mul_im]

private theorem offset_zero (t : BarySimplex 4) : referenceOffset t = 0 → t = parameter := by
  intro h
  apply (recentered_eq_zero parameter t).mp
  have e : packAxes (LocalChamber.recentered parameter t) = 0 := by
    rw [← offset_components,h]
    funext i; fin_cases i <;> rfl
  funext i
  fin_cases i
  exacts [congrArg Complex.re (congrFun e 0),congrArg Complex.im (congrFun e 0),
    congrArg Complex.re (congrFun e 1),congrArg Complex.im (congrFun e 1)]

private abbrev puncture := ({affineVertex 0}ᶜ : Set projectorPlane)
private abbrev modelClass (f : Simplex 4 projectorPlane) (hf : Set.MapsTo f faces puncture) :=
  LocalChains.ofCycle (Set.subset_univ puncture) (simplexCycle f hf)

private theorem class_congr {f g : Simplex 4 projectorPlane} (hf : Set.MapsTo f faces puncture)
    (hg : Set.MapsTo g faces puncture) (h : f = g) : modelClass f hf = modelClass g hg := by
  subst g; rfl

private theorem chart_coefficients (z : Coordinates) :
    recenter (coefficientChart z) = affineVertex ![z.1,z.2] := by
  change recenter (monicQuadratic (centerB+z.1) (centerC+z.2)) = _
  rw [recenter_monic]
  simp

/-- The base (unrotated) alternated Pham cycle meets Yang–Yu's first plane
with intersection number +1, in the same normalization as the projective plane. -/
theorem ds_first_intersection_one :
    (yangYuPlane 0).intersectionFunctional (dsOrderedClass false) = (1 : ℚ) := by
  let W : Set (BarySimplex 4) := {t | ∃ h : referenceOffset t ∈ regularPatch,
    referenceSimplex true true 0 t = coefficientChart ((TopPair.Hom.fst regularMap) ⟨referenceOffset t,h⟩)}
  have hW : W ∈ 𝓝 parameter := reference_local_formula
  obtain ⟨s,hs,hsmall⟩ := exists_shrink_into parameter hW
  let σ := shrink parameter s
  let u : C(BarySimplex 4,regularPatch) := ⟨fun t => ⟨referenceOffset (σ t),(hsmall t).choose⟩,
    (referenceOffset_continuous.comp σ.continuous).subtype_mk _⟩
  have hσ (t : BarySimplex 4) (ht : t ∈ faces) : σ t ≠ parameter := by
    obtain ⟨i,hi⟩ := ht
    intro e
    have h := congrArg (fun x : BarySimplex 4 => x.val i) e
    change (1-s.val)*parameter.val i + s.val*t.val i = parameter.val i at h
    rw [hi,mul_zero,add_zero] at h
    nlinarith [mul_pos hs (parameter_interior i)]
  have hu : ∀ t ∈ faces, (u t).val ≠ 0 :=
    fun t ht he => hσ t ht (offset_zero _ he)
  have hrf : referenceModel.comp σ = regularReference u := by
    ext t : 1
    let z : Coordinates := (TopPair.Hom.fst regularMap) (u t)
    have he : referenceSimplex true true 0 (σ t) = coefficientChart z := (hsmall t).choose_spec
    exact (congrArg recenter he).trans (chart_coefficients z)
  have hgf : simplexModel.comp σ = regularAffine u := by
    ext t : 1
    change affineVertex (packAxes (LocalChamber.recentered parameter (σ t))) =
      affineVertex ![(referenceOffset (σ t)).1,(referenceOffset (σ t)).2]
    rw [offset_components]
  have ref_fiber (t : BarySimplex 4) := (referenceModel_at_vertex t).mp
  have model_fiber (t : BarySimplex 4) := (simplexModel_at_vertex t).mp
  have smallFace (f : Simplex 4 projectorPlane) (hf : ∀ t, f t = affineVertex 0 → t = parameter) :
      Set.MapsTo (f.comp σ) faces puncture := fun t ht he => hσ t ht (hf (σ t) he)
  apply ds_first_intersection_of_models referenceModel_boundary simplexModel_boundary
  calc
    _ = modelClass (referenceModel.comp σ) (smallFace _ ref_fiber) :=
      simplexClass_shrink _ _ _ parameter_interior ref_fiber s hs
    _ = modelClass (regularReference u) (regularReference_boundary u hu) := class_congr _ _ hrf
    _ = modelClass (regularAffine u) (regularAffine_boundary u hu) := regular_simplex_classes u hu
    _ = modelClass (simplexModel.comp σ) (smallFace _ model_fiber) := class_congr _ _ hgf.symm
    _ = _ := (simplexClass_shrink _ _ _ parameter_interior model_fiber s hs).symm

theorem ds_first_intersection_eq_formula :
    (yangYuPlane 0).intersectionFunctional (dsOrderedClass false) = (dsBaseRow 0 : ℚ) := by
  rw [ds_first_intersection_one]
  norm_num [dsBaseRow]

end
end OMA.FermatFourfold.Pham.PlaneCalibration
