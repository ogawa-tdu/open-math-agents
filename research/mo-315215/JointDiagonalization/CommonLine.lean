import JointDiagonalization.Basic

/-! The singular commutator criterion for a noncommuting complex matrix pair in dimension two. -/

namespace JointDiagonalization

private theorem upper_of_lowerLeft {A : Mat 2} (h : A 1 0 = 0) : Upper A := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | exact h | exact ((by decide : ¬ _) hij).elim

private def lineBasis (s : ℂ) : BasisChange 2 where
  val := !![0, 1; 1, -s]
  inv := !![s, 1; 1, 0]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private theorem conjugate_lineBasis_lowerLeft (s : ℂ) (A : Mat 2) :
    conjugate (lineBasis s) A 1 0 =
      A 0 1 + (A 0 0 - A 1 1) * s - A 1 0 * s ^ 2 := by
  simp [conjugate, lineBasis, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  ring

/-- A nonzero singular commutator determines a common eigenline, its image. -/
theorem jointlyTriangularizable_of_det_commutator_eq_zero {A B : Mat 2}
    (hn : ¬ Commute A B) (hd : (A * B - B * A).det = 0) :
    JointlyTriangularizable A B := by
  let C := A * B - B * A
  have htr : C 1 1 = -C 0 0 := by
    simp [C, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  have hdet : C 0 0 ^ 2 + C 0 1 * C 1 0 = 0 := by
    change C.det = 0 at hd
    rw [Matrix.det_fin_two, htr] at hd
    linear_combination -hd
  -- Both tr(A C) and tr(B C) vanish by cyclicity of trace.
  let annihilates := fun (M : Mat 2) =>
    (M 0 0 - M 1 1) * C 0 0 + M 0 1 * C 1 0 + M 1 0 * C 0 1 = 0
  have hA : annihilates A := by
    simp [annihilates, C, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  have hB : annihilates B := by
    simp [annihilates, C, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  by_cases hz : C 1 0 = 0
  · have hx : C 0 0 = 0 := by simpa [hz] using hdet
    have hy : C 0 1 ≠ 0 := by
      intro hy
      apply hn
      change A * B = B * A
      apply sub_eq_zero.mp
      change C = 0
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hx, hy, hz, htr]
    have hu (M : Mat 2) (hm : annihilates M) : Upper (conjugate 1 M) := by
      simp [conjugate]
      apply upper_of_lowerLeft
      simpa [annihilates, hx, hz, hy] using hm
    exact ⟨1, hu A hA, hu B hB⟩
  · have hu (M : Mat 2) (hm : annihilates M) :
        Upper (conjugate (lineBasis (C 0 0 / C 1 0)) M) := by
      apply upper_of_lowerLeft
      rw [conjugate_lineBasis_lowerLeft]
      dsimp [annihilates] at hm
      field_simp [hz]
      linear_combination C 1 0 * hm - M 1 0 * hdet
    exact ⟨_, hu A hA, hu B hB⟩

end JointDiagonalization
