import HodgeFermatPhamLocalEvaluation

/-! The oriented local target in its ordinary complex affine chart. -/
namespace OMA.FermatFourfold.Pham.LocalEvaluation
open AlgebraicTopology CategoryTheory CategoryTheory.Limits Topology
open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles OMA.SingularComparison
open OMA.SegreGeometry OMA.ProjectorCells OMA.HolomorphicSurface StandardPlane
noncomputable section

private def vector (z : Slice) : Fin 3 → ℂ := Fin.cons 1 z
private theorem vector_ne (z : Slice) : vector z ≠ 0 := fun h => one_ne_zero (congrFun h 0)

/-- The two normal coordinates as ordinary affine coordinates on the target projective plane. -/
def affineVertex : C(Slice,projectorPlane) :=
  ⟨fun z => ⟨projPt (vector z),vector z,vector_ne z,rfl⟩, by
    apply Continuous.subtype_mk
    refine continuous_iff_continuousAt.mpr fun z =>
      (differentiableAt_projPt (vector_ne z)).continuousAt.comp ?_
    apply Continuous.continuousAt
    apply continuous_pi
    intro i
    cases i using Fin.cases with
    | zero => exact continuous_const
    | succ j => exact continuous_apply j⟩

private def chart : Set projectorPlane := {p | p.val (0,0) ≠ 0}
private theorem chart_open : IsOpen chart :=
  isOpen_ne_fun ((continuous_apply _).comp continuous_subtype_val) continuous_const

private theorem diag_nonzero {u : Fin 3 → ℂ} (hu : u ≠ 0) :
    projPt u (0,0) ≠ 0 ↔ u 0 ≠ 0 := by
  change u 0 * star (u 0) / (∑ j, u j * star (u j)) ≠ 0 ↔ _
  constructor
  · intro h he; exact h (by simp [he])
  · intro h; exact div_ne_zero (mul_ne_zero h (by simpa using h)) (projPt_den_ne_zero hu)

private theorem dehom {u : Fin 3 → ℂ} (hu : u ≠ 0) (h₀ : u 0 ≠ 0) (j : Fin 2) :
    projPt u (j.succ,0) / projPt u (0,0) = (u 0)⁻¹ * u j.succ := by
  let d := ∑ k, u k * star (u k)
  have hd : d ≠ 0 := projPt_den_ne_zero hu
  change (u j.succ * star (u 0) / d) / (u 0 * star (u 0) / d) = _
  field_simp [hd,h₀, show star (u 0) ≠ 0 by simpa using h₀]

private def chartHomeomorph : Slice ≃ₜ chart where
  toFun z := ⟨affineVertex z, (diag_nonzero (vector_ne z)).mpr one_ne_zero⟩
  invFun p j := p.val.val (j.succ,0) / p.val.val (0,0)
  left_inv z := by
    funext j
    exact (dehom (vector_ne z) one_ne_zero j).trans (by simp [vector])
  right_inv p := by
    obtain ⟨⟨_,u,hu,rfl⟩,hp⟩ := p
    have h₀ := (diag_nonzero hu).mp hp
    apply Subtype.ext
    apply Subtype.ext
    change projPt (vector (fun j : Fin 2 => projPt u (j.succ,0) / projPt u (0,0))) = projPt u
    have he : vector (fun j : Fin 2 => projPt u (j.succ,0) / projPt u (0,0)) = (u 0)⁻¹ • u := by
      funext k
      cases k using Fin.cases with
      | zero => exact (inv_mul_cancel₀ h₀).symm
      | succ j => exact dehom hu h₀ j
    rw [he,projector_scale _ (inv_ne_zero h₀)]
  continuous_toFun := affineVertex.continuous.subtype_mk _
  continuous_invFun := continuous_pi fun j =>
    ((continuous_apply _).comp (continuous_subtype_val.comp continuous_subtype_val)).div
      ((continuous_apply _).comp (continuous_subtype_val.comp continuous_subtype_val)) (fun p => p.property)

private theorem affineVertex_zero : (affineVertex 0).val = PlaneLocalClass.vertex := by
  change projPt (vector 0) = projPt ![1,0,0]
  congr 1
  funext j
  fin_cases j <;> rfl

theorem affineVertex_eq_iff (z : Slice) : (affineVertex z).val = PlaneLocalClass.vertex ↔ z = 0 := by
  constructor
  · intro h
    apply chartHomeomorph.injective
    exact Subtype.ext (Subtype.ext (h.trans affineVertex_zero.symm))
  · rintro rfl; exact affineVertex_zero

def chartPair : slicePair ⟶ vertexPair :=
  TopPair.ofHom (TopCat.ofHom affineVertex) (TopCat.ofHom
    (Y := TopCat.of PlaneLocalClass.punctured) ⟨fun z : ({0}ᶜ : Set Slice) =>
      ⟨(affineVertex z.val).val,(affineVertex z.val).property, fun h => z.property ((affineVertex_eq_iff _).mp h)⟩,
      (continuous_subtype_val.comp (affineVertex.continuous.comp continuous_subtype_val)).subtype_mk _⟩)
    (by rfl)

instance chartPair_isIso : IsIso (H.map chartPair) := by
  have he : IsEmbedding affineVertex := IsEmbedding.subtypeVal.comp chartHomeomorph.isEmbedding
  have hr : Set.range (TopPair.Hom.fst chartPair) = chart := by
    ext p
    constructor
    · rintro ⟨z,rfl⟩; exact (chartHomeomorph z).property
    · intro hp; exact ⟨chartHomeomorph.symm ⟨p,hp⟩,congrArg Subtype.val (chartHomeomorph.apply_symm_apply ⟨p,hp⟩)⟩
  have ha : Set.range vertexPair.map = {p : projectorPlane | p.val ≠ PlaneLocalClass.vertex} := by
    ext p
    exact ⟨fun ⟨z,h⟩ => h ▸ z.property.2, fun h => ⟨⟨p.val,p.property,h⟩,rfl⟩⟩
  have hex := TopPair.homotopyEquivalences_of_excision chartPair he (by
    rw [ha]
    ext p
    constructor
    · rintro ⟨w,rfl⟩
      exact ⟨⟨w.val,rfl⟩,fun h => w.property ((affineVertex_eq_iff _).mp h)⟩
    · rintro ⟨⟨z,rfl⟩,h⟩
      exact ⟨⟨z,fun hz => h ((affineVertex_eq_iff _).mpr hz)⟩,rfl⟩) (by
    rw [hr,ha]
    change closure (chartᶜ : Set projectorPlane) ⊆ interior {p : projectorPlane | p.val ≠ PlaneLocalClass.vertex}
    rw [chart_open.isClosed_compl.closure_eq]
    have ho : IsOpen {p : projectorPlane | p.val ≠ PlaneLocalClass.vertex} :=
      isOpen_ne_fun continuous_subtype_val continuous_const
    rw [ho.interior_eq]
    intro p hp h
    exact hp ((show affineVertex 0 = p from Subtype.ext (affineVertex_zero.trans h.symm)) ▸ (chartHomeomorph 0).property)) coeff
  obtain ⟨e,hh⟩ := hex
  change IsIso (HomologicalComplex.homologyMap (SSetPair.chainComplexMap (TopPair.toSSetPair.map chartPair) coeff) 4)
  rw [← hh]
  exact (e.toHomologyIso 4).isIso_hom

/-- The orientation in the normal `ℂ²` chart, fixed by the normalized projective plane. -/
def complexSliceGenerator : H.obj slicePair := (asIso (H.map chartPair)).inv vertexGenerator

theorem chartPair_generator : H.map chartPair complexSliceGenerator = vertexGenerator :=
  ConcreteCategory.congr_hom ((asIso (H.map chartPair)).inv_hom_id) _

theorem complexSliceGenerator_ne_zero : complexSliceGenerator ≠ 0 := by
  intro h
  apply vertexGenerator_ne_zero
  rw [← chartPair_generator,h,map_zero]

end
end OMA.FermatFourfold.Pham.LocalEvaluation
