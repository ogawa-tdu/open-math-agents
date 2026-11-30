import HodgeCellularDisks
import HodgeCellularBouquet

namespace OMA.CellularDisks
open OMA.ProjectorCells Metric
noncomputable section

abbrev unitSphere (E : Type*) [NormedAddCommGroup E] := ↥(Metric.sphere (0 : E) 1)
abbrev realSphere (d : ℕ) := unitSphere (EuclideanSpace ℝ (Fin d))

/-- Real and imaginary parts give coordinates on the realification, after
concatenating the two complex coordinate lists. -/
def realCoordinates (i j : ℕ) : (V i × V j) ≃L[ℝ] EuclideanSpace ℝ (Fin (2*(i+j))) := by
  let c := ((EuclideanSpace.finAddEquivProd (𝕜 := ℂ) (n := i) (m := j)).symm.trans
    (EuclideanSpace.equiv (Fin (i+j)) ℂ)).toLinearEquiv.restrictScalars ℝ
  let parts : ℂ ≃ₗ[ℝ] (Fin 2 → ℝ) :=
    Complex.equivRealProdLm.trans (LinearEquiv.finTwoArrow ℝ ℝ).symm
  let flatten : (Fin (i+j) → Fin 2 → ℝ) ≃ₗ[ℝ] (Fin (i+j) × Fin 2 → ℝ) :=
    { (Equiv.curry (Fin (i+j)) (Fin 2) ℝ).symm with
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let reorder : Fin (i+j) × Fin 2 ≃ Fin (2*(i+j)) := (Equiv.prodComm _ _).trans finProdFinEquiv
  let w := ((c.trans (LinearEquiv.piCongrRight (fun _ => parts))).trans flatten).trans
    (LinearEquiv.piCongrLeft ℝ (fun _ => ℝ) reorder)
  exact (w.trans (EuclideanSpace.equiv _ ℝ).symm.toLinearEquiv).toContinuousLinearEquiv

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem nonzero_image (L : E ≃L[ℝ] F) (x : unitSphere E) : L x.val ≠ 0 :=
  (map_ne_zero_iff L L.injective).mpr (ne_of_mem_sphere x.property one_ne_zero)

private def radialMap (L : E ≃L[ℝ] F) (x : unitSphere E) : unitSphere F :=
  ⟨‖L x.val‖⁻¹ • L x.val, by
    rw [mem_sphere_zero_iff_norm,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr (nonzero_image L x))]⟩

private theorem radial_back (L : E ≃L[ℝ] F) (x : unitSphere E) :
    radialMap L.symm (radialMap L x) = x := by
  apply Subtype.ext
  change ‖L.symm (‖L x.val‖⁻¹ • L x.val)‖⁻¹ • L.symm (‖L x.val‖⁻¹ • L x.val) = x.val
  rw [map_smul,L.symm_apply_apply,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    mem_sphere_zero_iff_norm.mp x.property,mul_one,inv_inv,smul_smul,
    mul_inv_cancel₀ (norm_ne_zero_iff.mpr (nonzero_image L x)),one_smul]

private theorem radial_continuous (L : E ≃L[ℝ] F) : Continuous (radialMap L) := by
  apply Continuous.subtype_mk
  have h := L.continuous.comp (continuous_subtype_val (p := fun x : E => x ∈ Metric.sphere 0 1))
  exact (h.norm.inv₀ (fun x => norm_ne_zero_iff.mpr (nonzero_image L x))).smul h

/-- The induced map on rays normalizes by the target norm in each direction. -/
def radialSphereEquiv (L : E ≃L[ℝ] F) : unitSphere E ≃ₜ unitSphere F where
  toFun := radialMap L
  invFun := radialMap L.symm
  left_inv := radial_back L
  right_inv := radial_back L.symm
  continuous_toFun := radial_continuous L
  continuous_invFun := radial_continuous _

abbrev productBoundary (i j : ℕ) : Set (disk i × disk j) :=
  {z | ‖z.1.val‖ = 1 ∨ ‖z.2.val‖ = 1}

private theorem max_norm_one {i j : ℕ} (x : productBoundary i j) :
    max ‖x.val.1.val‖ ‖x.val.2.val‖ = 1 := by
  rcases x.property with h | h
  · rw [h,max_eq_left (mem_closedBall_zero_iff.mp x.val.2.property)]
  · rw [h,max_eq_right (mem_closedBall_zero_iff.mp x.val.1.property)]

private def toDisks {i j : ℕ} (x : unitSphere (V i × V j)) : ↥(productBoundary i j) := by
  have h : max ‖x.val.1‖ ‖x.val.2‖ = 1 := mem_sphere_zero_iff_norm.mp x.property
  refine ⟨(⟨x.val.1,mem_closedBall_zero_iff.mpr ((le_max_left _ _).trans h.le)⟩,
    ⟨x.val.2,mem_closedBall_zero_iff.mpr ((le_max_right _ _).trans h.le)⟩),?_⟩
  rcases le_total ‖x.val.1‖ ‖x.val.2‖ with h' | h'
  · exact Or.inr ((max_eq_right h').symm.trans h)
  · exact Or.inl ((max_eq_left h').symm.trans h)

private def boundaryMaxSphere (i j : ℕ) : productBoundary i j ≃ₜ unitSphere (V i × V j) where
  toFun x := ⟨(x.val.1.val,x.val.2.val),mem_sphere_zero_iff_norm.mpr (max_norm_one x)⟩
  invFun := toDisks
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := ((continuous_subtype_val.comp continuous_subtype_val.fst).prodMk
    (continuous_subtype_val.comp continuous_subtype_val.snd)).subtype_mk _
  continuous_invFun := ((continuous_subtype_val.fst.subtype_mk _).prodMk
    (continuous_subtype_val.snd.subtype_mk _)).subtype_mk _

/-- The actual product attaching boundary is the sphere in real dimension
2(i+j). For a positive-dimensional cell its sphere has dimension 2(i+j)-1. -/
def productBoundarySphere (i j : ℕ) : productBoundary i j ≃ₜ realSphere (2*(i+j)) :=
  (boundaryMaxSphere i j).trans (radialSphereEquiv (realCoordinates i j))

theorem productBoundarySphere_apply (i j : ℕ) (x : productBoundary i j) :
    (productBoundarySphere i j x).val =
      ‖realCoordinates i j (x.val.1.val,x.val.2.val)‖⁻¹ •
        realCoordinates i j (x.val.1.val,x.val.2.val) := rfl

/-- Applies directly to the boundary used in the skeleton quotient. -/
def attachingBoundarySphere (ij : Fin 3 × Fin 3) :
    OMA.SegreSkeleton.diskBoundary ij ≃ₜ realSphere (OMA.ProjectorCells.realCellDimension ij) :=
  productBoundarySphere ij.1.val ij.2.val

theorem zero_cell_boundary_empty : IsEmpty (productBoundary 0 0) := by
  exact ⟨fun x => by
    have y := productBoundarySphere 0 0 x
    have e : y.val = 0 := by ext i; exact Fin.elim0 i
    have h := mem_sphere_zero_iff_norm.mp y.property
    rw [e,norm_zero] at h
    exact zero_ne_one h⟩

end
end OMA.CellularDisks
