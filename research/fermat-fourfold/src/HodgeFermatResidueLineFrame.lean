import HodgeFermatResidueLineChart
import HodgeFermatResidueAdjunctionFrame

/-! The (4,0) term in fixed holomorphic coordinates on the chart of the
affine line (3,−6,4,5,t,−t). -/
namespace OMA.FermatFourfold.Pham.CanonicalVanishing.LineChart
open GlobalResidue ResidueCech
noncomputable section
set_option maxRecDepth 4096

private theorem sparse_column {k : ℕ} (M : Matrix (Fin (k+1)) (Fin (k+1)) ℂ)
    (h : ∀ i : Fin k, M i.succ 0 = 0) : M.det = M 0 0 * (M.submatrix Fin.succ Fin.succ).det := by
  rw [Matrix.det_succ_column_zero,Fin.sum_univ_succ]
  simp [h]

private theorem sparse_row {k : ℕ} (M : Matrix (Fin (k+1)) (Fin (k+1)) ℂ)
    (h : ∀ i : Fin k, M 0 i.succ = 0) : M.det = M 0 0 * (M.submatrix Fin.succ Fin.succ).det := by
  rw [Matrix.det_succ_row_zero,Fin.sum_univ_succ]
  simp [h]

private theorem correction_in_frame (z : V) (v : Fin 4 → V) :
    holomorphicComponent z v = correctionCoefficient z * frame z (normalized z) v := by
  have hs : frame z (normalized z) v = (GlobalResidue.mass z : ℂ)⁻¹ * frame z (normal z) v := by
    simp only [frame,normalized,map_smul,ContinuousAlternatingMap.smul_apply,smul_eq_mul]
  rw [hs]
  simp only [holomorphicComponent,correctionCoefficient,correctionNumerator,ContinuousAlternatingMap.smul_apply,
    smul_eq_mul,baseFour_apply,frame_eq_det,div_eq_mul_inv]
  ring

private theorem coordinate_frame {y : Four} (hy : y ∈ domain) (v : Fin 4 → Four) :
    frame (lift y) (coordinateNormal (lift y) 1) (fun j => fderiv ℝ lift y (v j)) =
      (3:ℂ) * ((branch y)^2)⁻¹ * Matrix.det v := by
  let d (j : Fin 4) := fderiv ℝ lift y (v j)
  let M : Matrix (Fin 6) (Fin 6) ℂ :=
    Matrix.vecCons (lift y) (Matrix.vecCons (coordinateNormal (lift y) 1) d)
  let N := M.submatrix Fin.succ Fin.succ
  have hd (j : Fin 4) : d j = Fin.cons 0 (Fin.cons (fderiv ℝ branch y (v j)) (v j)) := lift_derivative hy _
  have hM (i : Fin 5) : M i.succ 0 = 0 := by
    induction i using Fin.cases with
    | zero => change coordinateNormal (lift y) 1 0 = 0; simp [coordinateNormal]
    | succ i => change d i 0 = 0; rw [hd]; rfl
  have hN (i : Fin 4) : N 0 i.succ = 0 := by
    change coordinateNormal (lift y) 1 i.succ.succ = 0
    have hi : i.succ.succ ≠ (1 : Fin 6) := by fin_cases i <;> decide
    simp [coordinateNormal,hi]
  have hN₀ : N 0 0 = ((branch y)^2)⁻¹ := by
    change coordinateNormal (lift y) 1 1 = _
    simp only [coordinateNormal,Pi.single_eq_same]
    rfl
  have htail : N.submatrix Fin.succ Fin.succ = v := by
    funext i j
    change d i j.succ.succ = v i j
    rw [hd]
    rfl
  rw [frame_eq_det]
  change M.det = _
  rw [sparse_column M hM,sparse_row N hN,hN₀,htail,show M 0 0 = 3 from rfl,mul_assoc]

/-- Evaluation of the actual (4,0) correction on the four holomorphic chart
coordinates, including its meromorphic adjunction factor. -/
theorem chart_correction_value {y : Four} (hy : y ∈ domain) (v : Fin 4 → Four) :
    holomorphicComponent (lift y) (fun j => fderiv ℝ lift y (v j)) =
      ((3:ℂ)*correctionCoefficient (lift y)/(branch y)^2) * Matrix.det v := by
  have hn : gradient (lift y) (normalized (lift y)) = 1 := by
    rw [gradient_apply]
    exact normalized_first _ (lift_ne _)
  have hj : lift y 1 ≠ 0 := branch_ne hy
  rw [correction_in_frame,
    frame_normal_independent (lift_ne y) (radial_tangent _ (lift_level y)) hn (coordinate_transverse _ hj)
      (fun j => lift_tangent hy (v j)),coordinate_frame hy]
  ring

end
end OMA.FermatFourfold.Pham.CanonicalVanishing.LineChart
