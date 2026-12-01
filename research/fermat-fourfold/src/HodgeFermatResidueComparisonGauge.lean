import HodgeFermatResidueComparisonPrimitive

/-! Changing the homogeneous lift of the transverse direction adds a radial
vector. Its four contributions to the derivative of the numerator cancel
the change in the quadratic term of the denominator. -/
namespace OMA.FermatFourfold.Pham.MovingResidue
noncomputable section
set_option maxRecDepth 4096

theorem radial_normal (z w : Vector) (a : ℂ) :
    contraction z (w+a•z) = contraction z w := by
  simp [contraction]

private theorem contains_radial (z w : Vector) (v : Frame) (i : Fin 4) :
    contraction z w (Function.update v i z) = 0 := by
  rw [contraction_apply]
  apply Matrix.det_zero_of_row_eq (i.succ.succ_ne_zero).symm
  change z = Function.update v i z i
  simp

private theorem quadratic_gauge (z w : Vector) (a : ℂ) (hz : fermatValue z = 0) (hw : first z w = 1) :
    second z (w+a•z) = second z w + 2*a := by
  have h : second z (w+a•z) = second z w + 2*a*first z w + a^2 * fermatValue z := by
    unfold second first fermatValue
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [h,hz,hw]
  ring

theorem coefficient_gauge (z w : Vector) (v dw : Frame) (hz : fermatValue z = 0)
    (hw : first z w = 1) (a : ℂ) (da : Fin 4 → ℂ) :
    coefficient z (w+a•z) v (fun i => dw i + da i • z + a • v i) = coefficient z w v dw := by
  have e (i : Fin 4) : contraction z w (Function.update v i (dw i + da i • z + a • v i)) =
      contraction z w (Function.update v i (dw i)) + a * contraction z w v := by
    let f := (contraction z w).toAlternatingMap
    change f (Function.update v i (_+_)) = f _ + a • f v
    rw [f.map_update_add,f.map_update_add,f.map_update_smul,f.map_update_smul,Function.update_eq_self]
    change _ + da i • contraction z w (Function.update v i z) + _ = _
    rw [contains_radial,smul_zero,add_zero]
  simp only [coefficient,radial_normal,quadratic_gauge z w a hz hw,e,Finset.sum_add_distrib,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  ring

private theorem normal_chart_det (y : Fin 5 → ℂ) (m : Matrix (Fin 5) (Fin 5) ℂ) :
    Matrix.det (Matrix.vecCons (chartLift y) (fun i => tangentLift (m i))) = m.det := by
  let a : Matrix (Fin 6) (Fin 6) ℂ := Matrix.vecCons (chartLift y) (fun i => tangentLift (m i))
  have minor : a.submatrix (0 : Fin 6).succAbove (Fin.last 5).succAbove = m := by
    ext i j
    rw [Fin.succAbove_last,Fin.succAbove_zero]
    change Fin.snoc (α := fun _ : Fin 6 => ℂ) (m i) 0 j.castSucc = _
    rw [Fin.snoc_castSucc]
  have h₀ : a 0 (Fin.last 5) = -1 := by
    change chartLift y (Fin.last 5) = _
    simp only [chartLift,Fin.snoc_last]
  have hs (i : Fin 5) : a i.succ (Fin.last 5) = 0 := by
    change tangentLift (m i) (Fin.last 5) = _
    simp only [tangentLift,Fin.snoc_last]
  change a.det = _
  rw [Matrix.det_succ_column a (Fin.last 5), Fin.sum_univ_succ,minor,h₀]
  simp only [hs,mul_zero,zero_mul,Finset.sum_const_zero,add_zero]
  norm_num

theorem contraction_chart (y w : AffineTransgression.V) (v : AffineTransgression.Tangents) :
    contraction (chartLift y) (tangentLift w) (fun i => tangentLift (v i)) =
      AffineTransgression.frameDet w v := by
  rw [contraction_apply]
  have he : Matrix.vecCons (tangentLift w) (fun i => tangentLift (v i)) =
      fun j => tangentLift (Matrix.vecCons w v j) := by
    funext j
    cases j using Fin.cases <;> rfl
  rw [he]
  exact normal_chart_det y _

theorem coefficient_chart (y w : AffineTransgression.V) (v dw : AffineTransgression.Tangents) :
    coefficient (chartLift y) (tangentLift w) (fun i => tangentLift (v i)) (fun i => tangentLift (dw i)) =
      AffineTransgression.affineCoefficient y w v dw := by
  have he (i : Fin 4) : Function.update (fun i => tangentLift (v i)) i (tangentLift (dw i)) =
      fun j => tangentLift (Function.update v i (dw i) j) := by
    funext j
    by_cases h : j = i <;> simp [h]
  have hq : second (chartLift y) (tangentLift w) = AffineTransgression.quadraticNormal y w := by
    rw [second,Fin.sum_univ_castSucc]
    simp only [chartLift,tangentLift,Fin.snoc_last,Fin.snoc_castSucc,zero_pow (by decide : 2 ≠ 0),
      mul_zero, add_zero,AffineTransgression.quadraticNormal]
  simp only [coefficient,he,contraction_chart,hq,AffineTransgression.affineCoefficient]

end
end OMA.FermatFourfold.Pham.MovingResidue
