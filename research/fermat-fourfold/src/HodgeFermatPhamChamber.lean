import HodgeFermatPhamCycle
import HodgeSurfacePeriods
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # The real chamber integral for the affine Fermat volume form

On the real Fermat level set the restriction of the contraction of the
five-dimensional volume form with the Euler vector field is a Gelfand–Leray
form (with the normalization dF ∧ η = 3 vol). We evaluate the determinant in
squared barycentric coordinates. The resulting density extends continuously
to every face of the closed simplex.
-/

namespace OMA.FermatFourfold.Pham
open OMA.S_wp_hodge_conjecture MeasureTheory Filter
open scoped Topology

noncomputable section

private def db (i : Fin 5) : Param 4 →L[ℝ] ℝ :=
  Fin.cases (-(∑ j : Fin 4, ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) j))
    (fun j => ContinuousLinearMap.proj j) i

private theorem bary_deriv (i : Fin 5) (x : Param 4) : HasFDerivAt (fun y => bary y i) (db i) x := by
  cases i using Fin.cases with
  | zero =>
    have e : (fun y : Param 4 => bary y 0) = fun y => 1 + db 0 y := by
      funext y
      simp [bary,db,sub_eq_add_neg]
    rw [e]
    exact (db 0).hasFDerivAt.const_add 1
  | succ j => exact hasFDerivAt_apply j x

private def slope (i : Fin 5) (j : Fin 4) : ℤ :=
  Fin.cases (-1) (fun k => if j = k then 1 else 0) i

private theorem db_apply (i : Fin 5) (j : Fin 4) : db i (Pi.single j (1 : ℝ)) = (slope i j : ℝ) := by
  cases i using Fin.cases with
  | zero => simp [db,slope,Pi.single_apply]
  | succ k => by_cases h : j = k <;> simp [db,slope,h,eq_comm]

private theorem cofactor (i : Fin 5) :
    Matrix.det (fun r c : Fin 4 => slope (i.succAbove r) c) = (-1 : ℤ)^i.val := by
  revert i
  decide

private def radialFrame (x : Param 4) : Matrix (Fin 5) (Fin 5) ℝ :=
  fun i => Fin.cons (bary x i) (fun j => (slope i j : ℝ))

private theorem radialFrame_det (x : Param 4) : (radialFrame x).det = 1 := by
  conv_rhs => rw [← bary_sum x]
  rw [Matrix.det_succ_column_zero]
  apply Finset.sum_congr rfl
  intro i _
  have ee : ((radialFrame x).submatrix i.succAbove Fin.succ).det = (-1 : ℝ)^i.val := by
    let M : Matrix (Fin 4) (Fin 4) ℤ := fun r c => slope (i.succAbove r) c
    change (M.map (fun z : ℤ => (z : ℝ))).det = _
    rw [← Int.cast_det,show M.det = (-1 : ℤ)^i.val from cofactor i]
    push_cast
    rfl
  rw [ee]
  change (-1 : ℝ)^i.val * bary x i * (-1)^i.val = bary x i
  calc
    _ = ((-1 : ℝ) * (-1))^i.val * bary x i := by rw [mul_pow]; ring
    _ = _ := by norm_num

/-- Numerators of the five nonnegative affine Fermat coordinates. -/
def numerators (x : Param 4) (i : Fin 5) : ℝ := bary x i ^ 2

private theorem numerator_deriv (x : Param 4) (i : Fin 5) (j : Fin 4) :
    fderiv ℝ (fun y => numerators y i) x (Pi.single j 1) = 2 * bary x i * (slope i j : ℝ) := by
  have h : HasFDerivAt (fun y => numerators y i) (bary x i • db i + bary x i • db i) x := by
    simpa [numerators,pow_two] using (bary_deriv i x).fun_mul (bary_deriv i x)
  rw [h.fderiv]
  simp [db_apply]
  ring

private def numeratorFrame (x : Param 4) : Matrix (Fin 5) (Fin 5) ℝ :=
  fun i => Fin.cons (numerators x i) (fun j => fderiv ℝ (fun y => numerators y i) x (Pi.single j 1))

private theorem numeratorFrame_det (x : Param 4) :
    (numeratorFrame x).det = 16 * ∏ i, bary x i := by
  let scale : Fin 5 → ℝ := Fin.cons 1 (fun _ => 2)
  have he : numeratorFrame x = Matrix.of (fun i j => bary x i *
      (Matrix.of fun i j => scale j * radialFrame x i j) i j) := by
    funext i j
    cases j using Fin.cases with
    | zero => simp [numeratorFrame,numerators,scale,radialFrame,pow_two]
    | succ j => simp [numeratorFrame,numerator_deriv,scale,radialFrame]; ring
  rw [he,Matrix.det_mul_column,Matrix.det_mul_row,radialFrame_det]
  norm_num [scale,Fin.prod_univ_succ]
  ring

/-- The smooth density of the affine Fermat chamber in integration coordinates. -/
def density (x : Param 4) : ℝ := 16 * (∏ i, bary x i) / height x ^ 5

/-- On the last-coordinate chart where the affine cubic is Σyᵢ³ = 1. -/
def realCoordinates (x : Param 4) (i : Fin 5) : ℝ := (height x)⁻¹ * numerators x i

theorem realCoordinates_cubic (x : Param 4) : ∑ i, realCoordinates x i ^ 3 = 1 := by
  simp only [realCoordinates,mul_pow,← Finset.mul_sum,numerators,← pow_mul,inv_pow]
  change (height x ^ 3)⁻¹ * mass x = 1
  have e : height x ^ 3 = mass x := by
    rw [height,← Real.rpow_mul_natCast (mass_pos x).le]; norm_num
  rw [e,inv_mul_cancel₀ (mass_pos x).ne']

theorem chamber_coordinate_rep (s : Finset (Fin 5)) (t : BarySimplex 4) :
    chamber s t = projPt (Fin.snoc (fun i => phase s i * (realCoordinates (affine t) i : ℂ)) (-1)) := by
  let x := affine t
  have hn : (height x : ℂ) ≠ 0 := by
    exact_mod_cast (Real.rpow_pos_of_pos (mass_pos x) (1/3)).ne'
  change projPt (lift s x) = _
  symm
  rw [← OMA.ProjectorCells.projector_scale (height x : ℂ) hn]
  symm
  congr 1
  funext i
  induction i using Fin.lastCases with
  | last => simp only [lift, Fin.snoc_last,Pi.smul_apply,smul_eq_mul,mul_neg, mul_one]
  | cast j =>
    simp only [lift,Fin.snoc_castSucc,Pi.smul_apply,smul_eq_mul,realCoordinates,numerators,
      Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_pow]
    change _ = (height x : ℂ) * (phase s j * ((height x : ℂ)⁻¹ * (bary x j : ℂ)^2))
    field_simp

private def frameScaling (u : ℝ) (du : Fin 4 → ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  fun i j => (if i = j then u else 0) + (if i = 0 then Fin.cons (α := fun _ => ℝ) 0 du j else 0)

private theorem frameScaling_det (u : ℝ) (du : Fin 4 → ℝ) : (frameScaling u du).det = u^5 := by
  have upper : (frameScaling u du).IsUpperTriangular := by
    intro i j h
    change j < i at h
    have hi : i ≠ 0 := by intro e; subst i; exact (Fin.not_lt_zero j) h
    simp [frameScaling,ne_of_gt h,hi]
  rw [Matrix.det_of_isUpperTriangular upper]
  have di (i : Fin 5) : frameScaling u du i i = u := by
    by_cases h : i = 0 <;> simp [frameScaling,h]
  simp [di]

private theorem mul_frameScaling (A : Matrix (Fin 5) (Fin 5) ℝ) (u : ℝ) (du : Fin 4 → ℝ) (i j : Fin 5) :
    (A * frameScaling u du) i j = A i j * u + A i 0 * Fin.cons (α := fun _ => ℝ) 0 du j := by
  simp [Matrix.mul_apply,frameScaling,mul_add,mul_ite,Finset.sum_add_distrib]

/-- Evaluation of the Euler contraction on the four tangent columns of the
normalized chamber. This determinant uses the actual Fréchet derivatives. -/
def affineVolumePullback (x : Param 4) : ℝ := Matrix.det (fun i : Fin 5 =>
  Fin.cons (realCoordinates x i) (fun j => fderiv ℝ (fun y => realCoordinates y i) x (Pi.single j 1)))

theorem affineVolumePullback_eq_density (x : Param 4) : affineVolumePullback x = density x := by
  let k := fun y : Param 4 => (height y)⁻¹
  let dk := fun j : Fin 4 => fderiv ℝ k x (Pi.single j 1)
  have hK : DifferentiableAt ℝ k x := ((height_smooth 1).differentiable (by norm_num) x).inv
    (Real.rpow_pos_of_pos (mass_pos x) _).ne'
  have hN (i : Fin 5) : DifferentiableAt ℝ (fun y => numerators y i) x :=
    ((bary_smooth 1 i).differentiable (by norm_num) x).pow 2
  have he : (fun i : Fin 5 => Fin.cons (realCoordinates x i)
      (fun j => fderiv ℝ (fun y => realCoordinates y i) x (Pi.single j 1))) =
      numeratorFrame x * frameScaling (k x) dk := by
    funext i j
    rw [mul_frameScaling]
    cases j using Fin.cases with
    | zero => simp [realCoordinates,numeratorFrame,k,mul_comm]
    | succ j =>
      have h : HasFDerivAt (fun y => realCoordinates y i)
          (k x • fderiv ℝ (fun y => numerators y i) x + numerators x i • fderiv ℝ k x) x :=
        hK.hasFDerivAt.fun_mul (hN i).hasFDerivAt
      simp [h.fderiv,numeratorFrame,dk,mul_comm]
  rw [affineVolumePullback,he,Matrix.det_mul,numeratorFrame_det,frameScaling_det]
  simp [density, k, div_eq_mul_inv]

theorem density_continuous : Continuous density :=
  (continuous_const.mul (continuous_finsetProd _ fun i _ => (bary_smooth 1 i).continuous)).div
    ((height_smooth 1).continuous.pow 5) (fun x => pow_ne_zero _ (Real.rpow_pos_of_pos (mass_pos x) _).ne')

private theorem density_pos_of_bary {x : Param 4} (h : ∀ i, 0 < bary x i) : 0 < density x :=
  div_pos (mul_pos (by norm_num) (Finset.prod_pos fun i _ => h i))
    (pow_pos (Real.rpow_pos_of_pos (mass_pos x) _) _)

theorem affine_compact : IsCompact (OMA.S_wp_hodge_conjecture.stdSimplex 4) := by
  let f : BarySimplex 4 → Param 4 := fun t i => t.val i.succ
  have he : OMA.S_wp_hodge_conjecture.stdSimplex 4 = Set.range f := by
    ext x
    constructor
    · exact OMA.HolomorphicSurface.affineSimplex_barycentric
    · rintro ⟨t,rfl⟩
      have e := t.property.2
      rw [Fin.sum_univ_succ] at e
      exact ⟨fun i => t.property.1 i.succ, by dsimp [f]; linarith [t.property.1 0]⟩
  rw [he]
  exact isCompact_range (continuous_pi fun i => (continuous_apply i.succ).comp continuous_subtype_val)

/-- The integral here uses the official affine four-simplex and its Lebesgue measure. -/
theorem integral_density_pos : 0 < ∫ x in OMA.S_wp_hodge_conjecture.stdSimplex 4, density x := by
  let S := OMA.S_wp_hodge_conjecture.stdSimplex 4
  have nonneg : ∀ x ∈ S, 0 ≤ density x := by
    intro x hx
    have h : ∀ i, 0 ≤ bary x i :=
      fun i => Fin.cases (sub_nonneg.mpr hx.2) (fun j => hx.1 j) i
    exact div_nonneg (mul_nonneg (by norm_num) (Finset.prod_nonneg fun i _ => h i))
      (pow_nonneg (Real.rpow_pos_of_pos (mass_pos x) _).le _)
  apply (setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_iff' affine_compact.measurableSet).mpr (Eventually.of_forall nonneg))
    (density_continuous.continuousOn.integrableOn_compact affine_compact)).mpr
  let c : Param 4 := fun _ => 1/8
  apply Measure.measure_pos_of_mem_nhds (volume : Measure (Param 4)) (x := c)
  have hb : ∀ᶠ x in 𝓝 c, ∀ i, 0 < bary x i := by
    apply eventually_all.mpr
    intro i
    apply (bary_smooth 1 i).continuous.continuousAt (Ioi_mem_nhds _)
    cases i using Fin.cases <;> norm_num [bary,c]
  filter_upwards [hb] with x hx
  refine ⟨(density_pos_of_bary hx).ne', fun j => (hx j.succ).le, ?_⟩
  exact sub_nonneg.mp (hx 0).le

theorem integral_affineVolumePullback_pos :
    0 < ∫ x in OMA.S_wp_hodge_conjecture.stdSimplex 4, affineVolumePullback x := by
  simpa only [affineVolumePullback_eq_density] using integral_density_pos

end
end OMA.FermatFourfold.Pham
