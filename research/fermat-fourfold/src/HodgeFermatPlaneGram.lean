import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.FinCases
import Mathlib.LinearAlgebra.Pi

/-!
# The Gram matrix of the 21 planes on the Fermat cubic fourfold

The matrix below is (A.2) of Song Yang and Xun Yu, *On lattice polarizable cubic
fourfolds*, [arXiv:2103.09132](https://arxiv.org/abs/2103.09132). Its row and column
order is their order of the planes in Proposition 6.3. The computation concerns the
displayed integer matrix. Identifying its entries with an intersection pairing on
the official singular homology is a separate geometric statement.
-/

namespace OMA.FermatFourfold

/-- The integral intersection table in Yang–Yu, Appendix A, equation (A.2). -/
def planeGram : Matrix (Fin 21) (Fin 21) ℤ :=
  !![3, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 1, 0, 0, 0, 0, 0;
     -1, 3, 0, 1, 0, 1, 0, 1, 1, 1, 0, 0, 1, 1, 1, 0, 0, 1, 0, 1, 0;
     0, 0, 3, -1, 1, 0, 0, 1, 0, 1, -1, 0, 0, 1, 1, 1, 0, 0, 1, 0, 0;
     0, 1, -1, 3, 1, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 0, 1;
     0, 0, 1, 1, 3, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 1;
     0, 1, 0, 1, 0, 3, 1, 1, -1, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0;
     0, 0, 0, 1, 0, 1, 3, 1, -1, 0, 1, 1, 0, 0, 0, 1, 1, 1, -1, 1, 0;
     0, 1, 1, 0, 1, 1, 1, 3, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0;
     0, 1, 0, 0, 0, -1, -1, 0, 3, 1, 0, 0, 1, 1, 1, 0, 0, 0, 1, 0, 1;
     0, 1, 1, 0, 0, 0, 0, 1, 1, 3, 0, 0, 1, 1, 1, 0, 1, 0, 0, 0, 1;
     0, 0, -1, 1, 0, 1, 1, 0, 0, 0, 3, 1, 1, 0, 0, -1, 1, 0, 0, 1, 1;
     1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 3, -1, -1, 1, 0, 1, 0, 0, 1, 0;
     0, 1, 0, 0, 0, 1, 0, 1, 1, 1, 1, -1, 3, 1, 0, 0, 0, 1, 0, 0, 1;
     -1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 0, -1, 1, 3, 1, 1, 1, 0, 1, 0, 1;
     0, 1, 1, 0, 0, 0, 0, 1, 1, 1, 0, 1, 0, 1, 3, 0, 1, 0, 1, 1, 0;
     1, 0, 1, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 1, 0, 3, 0, 1, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 1, 1, 0, 1, 1, 0, 3, -1, 1, 0, 1;
     0, 1, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 1, 0, 0, 1, -1, 3, -1, 1, -1;
     0, 0, 1, 0, 1, 0, -1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 1, -1, 3, -1, 1;
     0, 1, 0, 0, -1, 1, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 1, -1, 3, -1;
     0, 0, 0, 1, 1, 0, 0, 0, 1, 1, 1, 0, 1, 1, 0, 0, 1, -1, 1, -1, 3]

/-- Columns performing integer column elimination.  Each column was divided by the
gcd of its coefficients, so the triangular factorization stays integral. -/
private def columnOperations : Matrix (Fin 21) (Fin 21) ℤ :=
  !![1, 1, 0, -3, 4, -2, 3, -48, -56, -18, 108, -578, -1749, 56, 42, -4413, -424, 1345, 665, -1062, 58;
     0, 3, 0, -9, 12, -6, 9, -144, -168, -54, 324, -296, -1386, -983, 131, -1684, 1807, -786, 694, -2222, 110;
     0, 0, 1, 8, -29, -5, -8, 13, -15, -295, 553, -736, -719, -2398, -62, -1217, 1521, 4084, -2036, -2519, 143;
     0, 0, 0, 24, -32, -10, -16, 164, -50, -225, 133, -805, 220, -1115, 32, 890, -1094, 3441, 871, 1546, -58;
     0, 0, 0, 0, 55, 5, 8, -151, 35, 255, -313, 570, 551, 920, 690, -597, -243, -2825, -1305, -232, -16;
     0, 0, 0, 0, 0, 26, -8, -56, 176, 103, -618, 751, -792, 811, -260, -128, 508, -1905, -3075, -1865, 69;
     0, 0, 0, 0, 0, 0, 31, -128, 92, 76, -456, -116, -195, -686, 1222, -5081, -1256, -2591, 3999, -404, 4;
     0, 0, 0, 0, 0, 0, 0, 276, -40, -245, 253, -169, -1154, 753, -2040, 2118, 302, 950, -1090, 1790, -70;
     0, 0, 0, 0, 0, 0, 0, 0, 362, -139, -383, 199, -1868, -724, -543, -642, 1503, 648, -3822, -2382, 102;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 650, -249, 334, -438, 36, 27, 1512, -1821, -1195, 2735, 1792, -104;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1217, -668, -3418, -1167, -7, 4118, 724, 1989, -1191, -2193, 101;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1438, 3861, 2052, -1934, -515, -2310, -3269, 971, 1953, -113;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6441, 41, 899, -619, -504, -2863, 1947, 2124, -116;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3203, -1939, -3952, -3821, -604, 706, 1366, -78;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3473, 1460, -918, -992, 138, -1339, 59;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8118, 1568, -2156, -1566, 377, -29;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5573, 3148, -4742, -2194, 118;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6223, 173, -705, 61;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6170, 3156, -148;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3277, -137;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 44]

private theorem operations_upper : columnOperations.IsUpperTriangular := by
  change ∀ ⦃i j : Fin 21⦄, j < i → columnOperations i j = 0
  intro i
  fin_cases i <;> decide

set_option maxHeartbeats 0 in
private theorem eliminated_lower : (planeGram * columnOperations).IsLowerTriangular := by
  change ∀ ⦃i j : Fin 21⦄, i < j → (planeGram * columnOperations) i j = 0
  intro i
  fin_cases i <;> decide

/-- The discriminant of the published 21-plane table. The certificate is checked by
triangularization and multiplicativity of the determinant. -/
theorem planeGram_det : planeGram.det = 27 := by
  have he := Matrix.det_mul planeGram columnOperations
  rw [Matrix.det_of_isLowerTriangular _ eliminated_lower,
    Matrix.det_of_isUpperTriangular operations_upper] at he
  have hu : (∏ i, columnOperations i i) ≠ 0 := by decide
  apply mul_right_cancel₀ hu
  rw [← he]
  decide

/-- Rational independence follows as soon as the 21 intersection functionals on the
chosen classes have the values in the table. The ambient space may be infinite-dimensional. -/
theorem linearIndependent_of_planeGram {V : Type*} [AddCommGroup V] [Module ℚ V]
    (classes : Fin 21 → V) (pairWith : Fin 21 → V →ₗ[ℚ] ℚ)
    (h : ∀ i j, pairWith j (classes i) = (planeGram i j : ℚ)) :
    LinearIndependent ℚ classes := by
  let gram := planeGram.map (fun x : ℤ ↦ (x : ℚ))
  have hdet : gram.det ≠ 0 := by
    change (planeGram.map (fun x : ℤ ↦ (x : ℚ))).det ≠ 0
    rw [← Int.cast_det, planeGram_det]
    decide
  apply LinearIndependent.of_comp (LinearMap.pi pairWith)
  have heq : (LinearMap.pi pairWith) ∘ classes = fun i ↦ gram i := by
    funext i j
    exact h i j
  rw [heq]
  exact Matrix.linearIndependent_rows_of_det_ne_zero hdet

/-- Coefficients of the square of the hyperplane class in Yang–Yu, equation (6.2). -/
def hyperplaneSquareCoefficients : Fin 21 → ℤ :=
  ![0, -1, -1, 1, 0, -1, 0, 1, -1, 1, -1, 1, 1, 1, -1, 0, -1, 0, 2, 2, 0]

/-- Pairing the listed hyperplane square with each basis vector gives degree one. -/
theorem planeGram_mulVec_hyperplaneSquare :
    planeGram.mulVec hyperplaneSquareCoefficients = fun _ ↦ 1 := by
  funext i
  revert i
  decide

end OMA.FermatFourfold

