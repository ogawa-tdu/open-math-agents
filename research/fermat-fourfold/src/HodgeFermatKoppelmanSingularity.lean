import HodgeFermatKoppelmanOffDiagonal

/-! Clearing the Gram denominator in the genuine determinant coefficient:
the three quotient-rule terms parallel to the Leray row disappear. -/
namespace OMA.FermatFourfold.Pham.KoppelmanOff
open Filter ResidueCharts
open scoped Topology
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

private def dotLinear (v : Homogeneous) : Homogeneous →L[ℂ] ℂ :=
  ∑ i, v i • ContinuousLinearMap.proj i

private theorem dotLinear_apply (v u : Homogeneous) : dotLinear v u = dot u v := by
  simp [dotLinear, dot, mul_comm]

private def numeratorLinear (w : Homogeneous) : Homogeneous →L[ℂ] Homogeneous :=
  dot (star w) w • ContinuousLinearMap.id ℂ _ - (dotLinear w).smulRight (star w)

private theorem numeratorLinear_apply (w t : Homogeneous) :
    numeratorLinear w t = lerayNumerator w t := by
  ext j
  simp [numeratorLinear, lerayNumerator, dotLinear_apply]

/-- A linear map on the independent conjugate target, dropping the pivot slot. -/
def affineNumerator (k : Fin 6) (w : Homogeneous) : Homogeneous →L[ℂ] Row :=
  (ContinuousLinearMap.pi fun j : Fin 5 =>
    ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 6 => ℂ) (k.succAbove j)).comp
    (numeratorLinear w)

theorem affineNumerator_apply (k : Fin 6) (w t : Homogeneous) (j : Fin 5) :
    affineNumerator k w t j = lerayNumerator w t (k.succAbove j) := by
  simp [affineNumerator, numeratorLinear_apply]

private def gramLinear (w z : Homogeneous) : Homogeneous →L[ℂ] ℂ :=
  (dotLinear z).comp (numeratorLinear w)

private theorem gramLinear_apply (w z t : Homogeneous) :
    gramLinear w z t = polarizedGram w z t := by
  simp [gramLinear, dotLinear_apply, numeratorLinear_apply, polarizedGram]

private theorem lerayRow_eq (k : Fin 6) (w z t : Homogeneous) :
    lerayRow k w z t = (polarizedGram w z t)⁻¹ • affineNumerator k w t := by
  ext j
  simp [lerayRow, affineNumerator_apply, div_eq_inv_mul]

private theorem lerayRow_derivative (k : Fin 6) (w z t u : Homogeneous)
    (ht : polarizedGram w z t ≠ 0) :
    fderiv ℂ (lerayRow k w z) t u =
      (polarizedGram w z t)⁻¹ • affineNumerator k w u +
      (-(polarizedGram w z u) / (polarizedGram w z t)^2) • affineNumerator k w t := by
  let G := gramLinear w z
  let N := affineNumerator k w
  have h0 : G t ≠ 0 := (gramLinear_apply w z t).symm ▸ ht
  have h := ((hasDerivAt_inv h0).comp_hasFDerivAt t G.hasFDerivAt).smul
    (N.hasFDerivAt (x := t))
  have he : lerayRow k w z = fun s => (G s)⁻¹ • N s := by
    funext s
    rw [lerayRow_eq, ← gramLinear_apply]
  rw [he, show fderiv ℂ (fun s => (G s)⁻¹ • N s) t = _ from h.fderiv]
  simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply]
  change (G t)⁻¹ • N u + (_ * G u) • N t = _
  rw [← gramLinear_apply, ← gramLinear_apply]
  congr 2
  change _ = -(G u) / G t ^ 2
  field_simp

private def shear (d : ℂ) (c : Fin 3 → ℂ) : Matrix (Fin 5) (Fin 5) ℂ :=
  !![1,0,0,0,0; 0,d,0,0,0; 0,c 0,d,0,0; 0,c 1,0,d,0; 0,c 2,0,0,d]

private theorem shear_det (d : ℂ) (c : Fin 3 → ℂ) : (shear d c).det = d^4 := by
  have ht : (shear d c).IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num [Fin.lt_def] at hij
  rw [Matrix.det_of_isLowerTriangular _ ht]
  simp [Fin.prod_univ_succ, shear, pow_succ, mul_assoc]

private theorem determinant_cancel (h n : Row) (v : Fin 3 → Row) (d : ℂ) (c : Fin 3 → ℂ) :
    determinant (Fin.cons h (Fin.cons (d • n) (fun i => d • v i + c i • n))) =
      d^4 * determinant (Fin.cons h (Fin.cons n v)) := by
  let M : Matrix (Fin 5) (Fin 5) ℂ := Fin.cons h (Fin.cons n v)
  have he : (Fin.cons h (Fin.cons (d • n) (fun i => d • v i + c i • n)) : Matrix (Fin 5) (Fin 5) ℂ) =
      shear d c * M := by
    ext i j
    rw [Matrix.mul_apply]
    fin_cases i <;> simp [shear, M, Fin.sum_univ_succ, Fin.cons, add_comm] <;> rfl
  change Matrix.det _ = _ * Matrix.det _
  rw [he, Matrix.det_mul, shear_det]

theorem polarizedKernel_cancel (k : Fin 6) (w z t : Homogeneous)
    (ht : polarizedGram w z t ≠ 0) (u : Fin 3 → Homogeneous) :
    polarizedKernel k w z t u =
      determinant (Fin.cons (affineRow k (Hefer.Projective.weightedHefer w z))
        (Fin.cons (affineNumerator k w t) (fun i => affineNumerator k w (u i)))) /
      (polarizedGram w z t)^4 := by
  change determinant (Fin.cons _ (Fin.cons (lerayRow k w z t)
    (fun i => fderiv ℂ (lerayRow k w z) t (u i)))) = _
  simp_rw [lerayRow_derivative k w z t _ ht]
  rw [lerayRow_eq, determinant_cancel, inv_pow, div_eq_inv_mul]

theorem ordinaryKernel_cancel (k : Fin 6) (w z : Homogeneous) (hG : KoppelmanGram.gram w z ≠ 0)
    (u : Fin 3 → Homogeneous) :
    polarizedKernel k w z (star z) u =
      determinant (Fin.cons (affineRow k (Hefer.Projective.weightedHefer w z))
        (Fin.cons (affineNumerator k w (star z - star w)) (fun i => affineNumerator k w (u i)))) /
      (KoppelmanGram.gram w z : ℂ)^4 := by
  have ht : polarizedGram w z (star z) ≠ 0 := by rw [polarizedGram_star]; exact_mod_cast hG
  have hn : affineNumerator k w (star w) = 0 := by
    ext j
    simp [affineNumerator_apply, lerayNumerator]
  rw [polarizedKernel_cancel k w z _ ht, map_sub, hn, sub_zero, polarizedGram_star]

end
end OMA.FermatFourfold.Pham.KoppelmanOff
