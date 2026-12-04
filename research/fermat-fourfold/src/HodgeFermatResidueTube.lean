import HodgeFermatPhamAffinePeriod
import HodgeFermatPhamChart

/-! # The homogeneous double-pole form on the radial tube

The order of the tangent directions is the positive complex contour first,
then the four oriented simplex directions. The section of the projective
chart has last coordinate −1. Both choices enter the sign of the residue.
-/

namespace OMA.FermatFourfold.Pham
open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles OMA.ProjectorCells
noncomputable section

def fermatValue (z : Fin 6 → ℂ) := ∑ i, z i ^ 3

/-- Evaluation of Ω/F² on five homogeneous tangent lifts. -/
def doublePole (z : Fin 6 → ℂ) (v : Fin 5 → Fin 6 → ℂ) : ℂ :=
  Matrix.det (Matrix.vecCons z v) / fermatValue z ^ 2

private def changeFrame (a : ℂ) (b : Fin 5 → ℂ) : Matrix (Fin 6) (Fin 6) ℂ :=
  fun i j => (if i = j then a else 0) +
    (if j = 0 then Fin.cons (α := fun _ => ℂ) 0 b i else 0)

private theorem changeFrame_det (a : ℂ) (b : Fin 5 → ℂ) :
    (changeFrame a b).det = a^6 := by
  have lower : (changeFrame a b).IsLowerTriangular := by
    intro i j h
    change i < j at h
    have hj : j ≠ 0 := fun e => (Fin.not_lt_zero i) (e ▸ h)
    simp [changeFrame, ne_of_lt h, hj]
  rw [Matrix.det_of_isLowerTriangular _ lower]
  have di (i : Fin 6) : changeFrame a b i i = a := by
    by_cases h : i = 0 <;> simp [changeFrame,h]
  simp [di]

/-- Rescaling the representative and shifting the tangent lifts by radial
vectors preserves Ω/F², including changes of local projective section. -/
theorem doublePole_change_lifts (z : Fin 6 → ℂ) (v : Fin 5 → Fin 6 → ℂ)
    (a : ℂ) (ha : a ≠ 0) (b : Fin 5 → ℂ) :
    doublePole (a • z) (fun i => a • v i + b i • z) = doublePole z v := by
  let M : Matrix (Fin 6) (Fin 6) ℂ := Matrix.vecCons z v
  have hm : Matrix.vecCons (a • z) (fun i => a • v i + b i • z) = changeFrame a b * M := by
    funext i j
    simp only [Matrix.mul_apply, changeFrame, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_ite_eq']
    cases i using Fin.cases <;> simp [M, Pi.smul_apply, smul_eq_mul]
  have hf : fermatValue (a • z) = a^3 * fermatValue z := by
    simp only [fermatValue, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]
  rw [doublePole, hm, Matrix.det_mul, changeFrame_det, hf, doublePole, mul_pow, ← pow_mul]
  change a^6 * M.det / (a^6 * fermatValue z ^ 2) = M.det / fermatValue z ^ 2
  exact mul_div_mul_left _ _ (pow_ne_zero 6 ha)

def chartLift (y : Fin 5 → ℂ) : Fin 6 → ℂ := Fin.snoc y (-1)
def tangentLift (w : Fin 5 → ℂ) : Fin 6 → ℂ := Fin.snoc w 0

theorem chartLift_value (y : Fin 5 → ℂ) : fermatValue (chartLift y) = (∑ i, y i^3) - 1 := by
  rw [fermatValue, Fin.sum_univ_castSucc]
  simp only [chartLift, Fin.snoc_last, Fin.snoc_castSucc]
  ring

/-- The homogeneous numerator restricts with a positive sign in this chart. -/
theorem doublePole_chart (y : Fin 5 → ℂ) (w : Matrix (Fin 5) (Fin 5) ℂ) :
    doublePole (chartLift y) (fun j => tangentLift (w j)) =
      w.det / ((∑ i, y i^3) - 1)^2 := by
  let A : Matrix (Fin 6) (Fin 6) ℂ := Matrix.vecCons (chartLift y) (fun j => tangentLift (w j))
  have minor : A.submatrix (0 : Fin 6).succAbove (Fin.last 5).succAbove = w := by
    ext i j
    rw [Fin.succAbove_last, Fin.succAbove_zero]
    change Fin.snoc (α := fun _ : Fin 6 => ℂ) (w i) 0 j.castSucc = w i j
    rw [Fin.snoc_castSucc]
  rw [doublePole,chartLift_value]
  change A.det / _ = _
  rw [Matrix.det_succ_column A (Fin.last 5), Fin.sum_univ_succ,minor]
  have h0 : A 0 (Fin.last 5) = -1 := by
    change Fin.snoc (α := fun _ : Fin 6 => ℂ) y (-1) (Fin.last 5) = -1
    rw [Fin.snoc_last]
  have h1 (j : Fin 5) : A j.succ (Fin.last 5) = 0 := by
    change Fin.snoc (α := fun _ : Fin 6 => ℂ) (w j) 0 (Fin.last 5) = 0
    rw [Fin.snoc_last]
  rw [h0]
  simp only [h1, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
  norm_num

def chartCoordinates (p : HSpace 5) (i : Fin 5) := readCoord i p

theorem chartCoordinates_eq (p : lastChart) : chartCoordinates p.val = (lastChartEquiv p).val := by
  funext i
  exact neg_div _ _

theorem chartCoordinates_cubic (p : lastChart) : ∑ i, chartCoordinates p.val i ^ 3 = 1 := by
  rw [chartCoordinates_eq]
  exact (lastChartEquiv p).property

def tubeLift (u : ℂ) (p : HSpace 5) : Fin 6 → ℂ := chartLift (u • chartCoordinates p)

theorem tubeLift_value (u : ℂ) (p : lastChart) : fermatValue (tubeLift u p.val) = u^3 - 1 := by
  rw [tubeLift,chartLift_value]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, chartCoordinates_cubic, mul_one]

theorem tubeLift_nonzero (u : ℂ) (p : HSpace 5) : tubeLift u p ≠ 0 := by
  intro he
  have hl := congrFun he (Fin.last 5)
  simp only [tubeLift,chartLift,Fin.snoc_last,Pi.zero_apply] at hl
  norm_num at hl

theorem tubeLift_complement (u : ℂ) (hu : u^3 ≠ 1) (p : lastChart) :
    projPt (tubeLift u p.val) ∈ points 5 \ cubic := by
  refine ⟨⟨_,tubeLift_nonzero _ _,rfl⟩, ?_⟩
  rintro ⟨v,hv,he,hF⟩
  obtain ⟨a,ha⟩ := scalar_multiple_of_projPt_eq hv he.symm
  have zero : fermatValue (tubeLift u p.val) = 0 := by
    rw [ha]
    simp only [fermatValue,Pi.smul_apply,smul_eq_mul,mul_pow,← Finset.mul_sum,hF,mul_zero]
  exact hu (sub_eq_zero.mp ((tubeLift_value u p).symm.trans zero))

theorem tubeLift_center (p : lastChart) : projPt (tubeLift 1 p.val) = p.val := by
  have eqn := congrArg Subtype.val (lastChartEquiv.symm_apply_apply p)
  rw [tubeLift,one_smul,chartCoordinates_eq]
  exact eqn

def chartVelocities (p : HSpace 5) (v : Fin 4 → HSpace 5) (j : Fin 4) (i : Fin 5) :=
  fderiv ℝ (readCoord i) p (v j)

theorem chart_diagonal_ne (p : lastChart) : p.val (Fin.last 5,Fin.last 5) ≠ 0 := by
  obtain ⟨z,hz,he,hF⟩ := p.property.1
  have hl : z (Fin.last 5) ≠ 0 := fun h => p.property.2.2 ⟨z,hz,he,h⟩
  rw [← he]
  exact div_ne_zero (mul_ne_zero hl (by simpa using hl)) (OMA.HolomorphicSurface.projPt_den_ne_zero hz)

/-- The normal vector in the determinant is the complex derivative of the
actual homogeneous section; the constant last coordinate has derivative zero. -/
theorem tube_normal_derivative (u : ℂ) (p : HSpace 5) (i : Fin 6) :
    HasDerivAt (fun w => tubeLift w p i) (tangentLift (chartCoordinates p) i) u := by
  induction i using Fin.lastCases with
  | last =>
    simp only [tubeLift,chartLift,tangentLift,Fin.snoc_last]
    exact hasDerivAt_const _ _
  | cast i =>
    simp only [tubeLift,chartLift,tangentLift,Fin.snoc_castSucc,Pi.smul_apply,smul_eq_mul]
    simpa using (hasDerivAt_id u).mul_const (chartCoordinates p i)

theorem tube_chart_derivative (u : ℂ) (p : lastChart) (v : HSpace 5) (i : Fin 6) :
    fderiv ℝ (fun x => tubeLift u x i) p.val v =
      tangentLift (u • fun j => fderiv ℝ (readCoord j) p.val v) i := by
  induction i using Fin.lastCases with
  | last =>
    simp only [tubeLift,chartLift,tangentLift,Fin.snoc_last]
    exact congrArg (fun L : HSpace 5 →L[ℝ] ℂ => L v) (hasFDerivAt_const (-1 : ℂ) p.val).fderiv
  | cast i =>
    simp only [tubeLift,chartLift,tangentLift,Fin.snoc_castSucc,Pi.smul_apply,smul_eq_mul,chartCoordinates]
    have hd := (readCoord_differentiableAt i p.val (chart_diagonal_ne p)).hasFDerivAt.const_smul u
    exact congrArg (fun L : HSpace 5 →L[ℝ] ℂ => L v) hd.fderiv

/-- Evaluation on the parameter derivatives of (u,t) ↦ [u y(t):−1].
The first derivative uses the complex contour parameter; the other four
differentiate the projective chart coordinates in the simplex directions. -/
def radialPullback (u : ℂ) (p : HSpace 5) (v : Fin 4 → HSpace 5) : ℂ :=
  doublePole (tubeLift u p) (fun j => tangentLift (Matrix.vecCons (chartCoordinates p)
    (fun k => u • chartVelocities p v k) j))

theorem radialPullback_eq (u : ℂ) (p : lastChart) (v : Fin 4 → HSpace 5) :
    radialPullback u p.val v = u^4 / (u^3 - 1)^2 * affineForm p.val v := by
  let A : Matrix (Fin 5) (Fin 5) ℂ := Matrix.vecCons (chartCoordinates p.val) (chartVelocities p.val v)
  let d : Fin 5 → ℂ := Fin.cons 1 (fun _ => u)
  have frame : Matrix.vecCons (chartCoordinates p.val) (fun k => u • chartVelocities p.val v k) =
      Matrix.of (fun j i => d j * A j i) := by
    funext j i
    cases j using Fin.cases <;> simp [d,A,Pi.smul_apply,smul_eq_mul]
  change doublePole (chartLift _) _ = _
  rw [doublePole_chart _ (Matrix.vecCons (chartCoordinates p.val) (fun k => u • chartVelocities p.val v k)),
    frame,Matrix.det_mul_column,affineForm_apply]
  simp only [Pi.smul_apply,smul_eq_mul,mul_pow,← Finset.mul_sum,chartCoordinates_cubic,mul_one]
  have hd : ∏ j, d j = u^4 := by simp [d,Fin.prod_univ_succ]
  rw [hd]
  change u^4 * A.det / (u^3 - 1)^2 = u^4 / (u^3 - 1)^2 * A.det
  ring

end
end OMA.FermatFourfold.Pham
