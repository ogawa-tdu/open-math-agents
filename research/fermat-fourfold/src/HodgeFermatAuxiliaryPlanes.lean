import HodgeFermatSymmetry
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.FinCases

/-! # Auxiliary paired-coordinate planes and their incidence matrix

Rows index the auxiliary planes and columns index the Yang–Yu planes.
A one denotes a single intersection point, a zero an empty intersection.
The accompanying geometric comparison checks these cases using the coordinates.
-/

namespace OMA.FermatFourfold

/-- Each row lists the three ordered coordinate pairs and their exponent vector.
The coordinate convention is the same as in `yangYuCoordinates`. -/
def auxiliaryCoordinates : Fin 21 → (Fin 6 → Fin 6) × (Fin 3 → Fin 3) :=
  ![(![0, 1, 2, 3, 4, 5], ![1, 0, 0]),
    (![0, 1, 2, 3, 4, 5], ![1, 1, 1]),
    (![0, 1, 2, 3, 4, 5], ![2, 1, 1]),
    (![0, 1, 2, 4, 3, 5], ![1, 1, 2]),
    (![0, 1, 2, 4, 3, 5], ![2, 1, 0]),
    (![0, 1, 2, 5, 3, 4], ![1, 1, 1]),
    (![0, 2, 1, 3, 4, 5], ![0, 1, 2]),
    (![0, 2, 1, 4, 3, 5], ![0, 0, 2]),
    (![0, 3, 1, 5, 2, 4], ![0, 0, 1]),
    (![0, 4, 1, 2, 3, 5], ![0, 2, 0]),
    (![0, 4, 1, 2, 3, 5], ![1, 0, 2]),
    (![0, 4, 1, 5, 2, 3], ![0, 0, 0]),
    (![0, 4, 1, 5, 2, 3], ![1, 0, 1]),
    (![0, 5, 1, 2, 3, 4], ![1, 0, 2]),
    (![0, 5, 1, 2, 3, 4], ![1, 1, 0]),
    (![0, 5, 1, 2, 3, 4], ![2, 0, 1]),
    (![0, 5, 1, 2, 3, 4], ![2, 1, 1]),
    (![0, 5, 1, 3, 2, 4], ![1, 1, 2]),
    (![0, 5, 1, 4, 2, 3], ![0, 0, 2]),
    (![0, 5, 1, 4, 2, 3], ![2, 0, 1]),
    (![0, 5, 1, 4, 2, 3], ![2, 1, 0])]

private theorem auxiliary_order_bijective (j : Fin 21) :
    Function.Bijective (auxiliaryCoordinates j).1 := by
  revert j
  decide

/-- The tester with equations ζ^e xₐ + xᵦ = 0 for its three coordinate pairs. -/
noncomputable def auxiliaryPlane (j : Fin 21) : PlaneData where
  order := Equiv.ofBijective _ (auxiliary_order_bijective j)
  phase r := cubicRoot ^ ((auxiliaryCoordinates j).2 r).val
  cube_one r := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, primitive_cubicRoot.pow_eq_one, one_pow]

theorem auxiliaryPlane_order (j : Fin 21) (r : Fin 6) :
    (auxiliaryPlane j).order r = (auxiliaryCoordinates j).1 r := rfl

theorem auxiliaryPlane_phase (j : Fin 21) (r : Fin 3) :
    (auxiliaryPlane j).phase r = cubicRoot ^ ((auxiliaryCoordinates j).2 r).val := rfl

/-- The mixed incidence table of the auxiliary planes against the original 21. -/
def auxiliaryIncidence : Matrix (Fin 21) (Fin 21) ℤ :=
  !![1, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0;
     0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 1, 1, 0;
     0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 1, 0;
     0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0;
     0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0;
     0, 1, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0;
     0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1;
     0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0;
     0, 1, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0;
     0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 1, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
     1, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1;
     0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0;
     0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1;
     1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0;
     0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1;
     1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1;
     1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 1, 0, 0, 0]

theorem auxiliaryIncidence_zero_or_one (j i : Fin 21) :
    auxiliaryIncidence j i = 0 ∨ auxiliaryIncidence j i = 1 := by
  revert i
  fin_cases j <;> decide

/-- The 441 plane pairs comprise 117 one-point incidences. -/
theorem auxiliaryIncidence_sum : (∑ j, ∑ i, auxiliaryIncidence j i) = 117 := by decide

/-- Rows added to earlier rows to provide nonzero pivots in column elimination. -/
private def addedRow : Fin 21 → Option (Fin 21) :=
  ![none, some 2, none, some 12, some 5, none, some 7, some 8, none, none, none, none, some 13, none, none, none, none, none, none, none, none]

private def rowOperations : Matrix (Fin 21) (Fin 21) ℤ := fun i j =>
  (if i = j then 1 else 0) + (if addedRow i = some j then 1 else 0)

private def prepared : Matrix (Fin 21) (Fin 21) ℤ := fun i j =>
  auxiliaryIncidence i j + (addedRow i).elim 0 (fun t => auxiliaryIncidence t j)

/-- An upper triangular integral column transformation. Each successive
column clears the entries above its diagonal in the row-prepared matrix. -/
private def columnOperations : Matrix (Fin 21) (Fin 21) ℤ :=
  !![1, 0, -1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 1, 10, -2, 3, -17, 39, -15, 13;
     0, 1, -1, 0, 0, 0, 0, 0, -1, 1, 1, -1, 0, -2, -2, -6, 6, -32, 56, -64, 32;
     0, 0, 1, 0, 0, -1, 0, 0, 0, 0, 0, -1, 0, -2, -8, -8, 8, -43, 66, -82, 38;
     0, 0, 0, 1, 0, 0, 0, 0, 1, -1, -1, 1, 0, 1, -8, 0, 0, -1, 11, 17, -19;
     0, 0, 0, 0, 1, 2, 0, -1, -1, 1, 0, 1, 0, 0, -18, -6, 4, -18, 13, -5, -1;
     0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0, 1, 3, 3, 5, -5, 27, -75, -49, 27;
     0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, -1, -1, -4, -7, -9, 8, -41, 118, -10, -2;
     0, 0, 0, 0, 0, 0, 0, 1, 2, -2, -1, 1, 0, 3, 12, 12, -11, 57, -109, 49, -19;
     0, 0, 0, 0, 0, 0, 0, 0, 1, -1, -1, 0, 0, 0, -12, -4, 3, -14, 6, -66, 30;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, -1, -2, -5, -3, 2, -9, 25, 47, -29;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, -1, -2, -11, -5, 4, -20, 35, -63, 29;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 2, 8, 8, -9, 51, -117, 45, -23;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 15, 9, -7, 33, -30, 54, -26;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 10, 6, -6, 33, -67, 47, -21;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 2, -1, 3, 4, -44, 20;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, -8, 42, -55, 7, -5;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -8, 14, -62, 34;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -48, -24, 16;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 37, 99, -49;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 92, -44;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8]

private theorem rows_upper : rowOperations.IsUpperTriangular := by
  change ∀ ⦃i j : Fin 21⦄, j < i → rowOperations i j = 0
  intro i
  fin_cases i <;> decide

set_option maxHeartbeats 0 in
private theorem rows_prepare : rowOperations * auxiliaryIncidence = prepared := by
  ext i j
  revert j
  fin_cases i <;> decide

private theorem columns_upper : columnOperations.IsUpperTriangular := by
  change ∀ ⦃i j : Fin 21⦄, j < i → columnOperations i j = 0
  intro i
  fin_cases i <;> decide

set_option maxHeartbeats 0 in
private theorem eliminated_lower : (prepared * columnOperations).IsLowerTriangular := by
  change ∀ ⦃i j : Fin 21⦄, i < j → (prepared * columnOperations) i j = 0
  intro i
  fin_cases i <;> decide

/-- The signed determinant of the auxiliary-row, Yang–Yu-column table. -/
theorem auxiliaryIncidence_det : auxiliaryIncidence.det = -27 := by
  have hunit : rowOperations.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular rows_upper]
    decide
  have hprepared : prepared.det = auxiliaryIncidence.det := by
    rw [← rows_prepare, Matrix.det_mul, hunit, one_mul]
  have h := Matrix.det_mul prepared columnOperations
  rw [Matrix.det_of_isLowerTriangular _ eliminated_lower, hprepared,
    Matrix.det_of_isUpperTriangular columns_upper] at h
  have hnonzero : (∏ i, columnOperations i i) ≠ 0 := by decide
  apply mul_right_cancel₀ hnonzero
  rw [← h]
  decide

theorem auxiliaryIncidence_abs_det : |auxiliaryIncidence.det| = 27 := by
  rw [auxiliaryIncidence_det]
  decide

end OMA.FermatFourfold
