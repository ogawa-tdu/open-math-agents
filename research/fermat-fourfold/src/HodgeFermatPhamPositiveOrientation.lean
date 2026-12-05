import HodgeFermatPhamAnchorIntersection

/-! Source orientation in the paired real coordinates (1,3,2,5).
The pivot is homogeneous coordinate 4, or barycentric coordinate 3. -/
namespace OMA.FermatFourfold.Pham
open OMA.S_wp_hodge_conjecture
noncomputable section

def positiveAxes : Fin 4 → Fin 5 := ![0,2,1,4]

def axisSign (s : Finset (Fin 5)) (i : Fin 5) : ℤ := if i ∈ s then -1 else 1

def pairedParameters (s : Finset (Fin 5)) (x : Param 4) (i : Fin 4) : ℝ :=
  (axisSign s (positiveAxes i) : ℝ) * bary x (positiveAxes i)

private def pairedMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  !![-1,-1,-1,-1; 0,1,0,0; 1,0,0,0; 0,0,0,1]

def pairedJacobian (s : Finset (Fin 5)) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => (axisSign s (positiveAxes i) : ℝ) * pairedMatrix i j

/-- The Jacobian is exact on finite differences, including at a chamber face. -/
theorem pairedParameters_sub (s : Finset (Fin 5)) (x y : Param 4) :
    pairedParameters s (x+y) - pairedParameters s x = (pairedJacobian s).mulVec y := by
  funext i
  have b (z : Param 4) : bary z 0 = 1 - ∑ j, z j := rfl
  have b₁ (z : Param 4) : bary z 1 = z 0 := rfl
  have b₂ (z : Param 4) : bary z 2 = z 1 := rfl
  have b₄ (z : Param 4) : bary z 4 = z 3 := rfl
  fin_cases i <;>
    simp [pairedParameters,pairedJacobian,pairedMatrix,positiveAxes,b,b₁,b₂,b₄,
      Matrix.mulVec,dotProduct,Fin.sum_univ_succ] <;> ring

private theorem pairedMatrix_det : pairedMatrix.det = 1 := by
  let M : Matrix (Fin 4) (Fin 4) ℤ := !![-1,-1,-1,-1; 0,1,0,0; 1,0,0,0; 0,0,0,1]
  have e : pairedMatrix = (Int.castRingHom ℝ).mapMatrix M := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [M,pairedMatrix]
  have minor (j : Fin 4) : (M.submatrix Fin.succ j.succAbove).det =
      if j = 2 then -1 else 0 := by
    rw [Matrix.det_fin_three]
    revert j
    decide
  have h : M.det = 1 := by
    rw [Matrix.det_succ_row_zero]
    simp only [minor, Fin.sum_univ_four]
    decide
  rw [e,← RingHom.map_det,h,map_one]

private theorem axisSigns (s : Finset (Fin 5)) (hs : (3 : Fin 5) ∉ s) :
    (-1 : ℤ)^s.card * ∏ i : Fin 4, axisSign s (positiveAxes i) = 1 := by
  revert s
  decide

/-- The alternating coefficient of each of the sixteen incident chambers
cancels the orientation changes of its signed barycentric coordinates. -/
theorem positiveChamber_weighted_det (s : Finset (Fin 5)) (hs : (3 : Fin 5) ∉ s) :
    (-1 : ℝ)^s.card * (pairedJacobian s).det = 1 := by
  have d : (pairedJacobian s).det =
      (∏ i : Fin 4, (axisSign s (positiveAxes i) : ℝ)) * pairedMatrix.det := by
    apply Matrix.det_mul_column
  rw [d,pairedMatrix_det,mul_one]
  exact_mod_cast axisSigns s hs

end
end OMA.FermatFourfold.Pham
