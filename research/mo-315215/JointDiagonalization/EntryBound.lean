import JointDiagonalization.Basic

/-! Bounded off-diagonal entries control the entire similarity orbit in dimension two. -/

namespace JointDiagonalization

private theorem root_norm_le (x a b : ℂ) (hx : x ^ 2 = a * x + b) :
    ‖x‖ ≤ ‖a‖ + ‖b‖ + 1 := by
  have hq : ‖x‖ ^ 2 ≤ ‖a‖ * ‖x‖ + ‖b‖ := calc
    ‖x‖ ^ 2 = ‖a * x + b‖ := by rw [← norm_pow, hx]
    _ ≤ ‖a‖ * ‖x‖ + ‖b‖ := by simpa only [norm_mul] using norm_add_le (a * x) b
  by_contra! h
  have hx1 : 1 < ‖x‖ := by linarith [norm_nonneg a, norm_nonneg b]
  have hmul := mul_lt_mul_of_pos_right h (show 0 < ‖x‖ by linarith)
  nlinarith [mul_nonneg (norm_nonneg b) (show 0 ≤ ‖x‖ - 1 by linarith)]

/-- Under a bound on the off-diagonal Frobenius norm, all entries of
`V A V⁻¹` are bounded uniformly in the invertible basis change `V`. -/
theorem exists_entry_bound (A : Mat 2) (L : ℝ) :
    ∃ R : ℝ, ∀ V : BasisChange 2, Real.sqrt (offEnergy (conjugate V A)) ≤ L →
      ∀ i j, ‖conjugate V A i j‖ ≤ R := by
  let D := ‖A.trace‖ + (‖A.det‖ + L ^ 2) + 1
  refine ⟨max L D, ?_⟩
  intro V hL
  let M := conjugate V A
  have htr : M.trace = A.trace := by
    dsimp [M, conjugate]
    rw [Matrix.trace_mul_cycle]
    simp
  have hdet : M.det = A.det := by
    have hinv := congrArg Matrix.det (Units.inv_mul V)
    simp only [Matrix.det_mul, Matrix.det_one] at hinv
    simp only [M, conjugate, Matrix.det_mul]
    rw [mul_comm _ A.det, mul_assoc, mul_comm (V : Mat 2).det, hinv, mul_one]
  have he : offEnergy M = ‖M 0 1‖ ^ 2 + ‖M 1 0‖ ^ 2 := by
    simp [offEnergy, Fin.sum_univ_two]
  have hs := Real.sq_sqrt (offEnergy_nonneg M)
  have hn := Real.sqrt_nonneg (offEnergy M)
  change Real.sqrt (offEnergy M) ≤ L at hL
  rw [he] at hs hn hL
  have h01 : ‖M 0 1‖ ≤ L := by nlinarith [sq_nonneg ‖M 1 0‖]
  have h10 : ‖M 1 0‖ ≤ L := by nlinarith [sq_nonneg ‖M 0 1‖]
  let b := -(A.det + M 0 1 * M 1 0)
  have hb : ‖b‖ ≤ ‖A.det‖ + L ^ 2 := calc
    ‖b‖ = ‖A.det + M 0 1 * M 1 0‖ := norm_neg _
    _ ≤ ‖A.det‖ + ‖M 0 1 * M 1 0‖ := norm_add_le _ _
    _ ≤ ‖A.det‖ + L ^ 2 := by
      rw [norm_mul, sq]
      exact add_le_add_right (mul_le_mul h01 h10 (norm_nonneg _) (hn.trans hL)) _
  have hdiag (i : Fin 2) : ‖M i i‖ ≤ D := by
    have hquad : M i i ^ 2 = A.trace * M i i + b := by
      dsimp [b]
      rw [← htr, ← hdet]
      fin_cases i <;> simp [Matrix.trace, Matrix.diag, Matrix.det_fin_two, Fin.sum_univ_two] <;> ring
    dsimp [D]
    linarith [root_norm_le _ _ _ hquad]
  intro i j
  fin_cases i <;> fin_cases j
  · exact (hdiag 0).trans (le_max_right L D)
  · exact h01.trans (le_max_left L D)
  · exact h10.trans (le_max_left L D)
  · exact (hdiag 1).trans (le_max_right L D)

end JointDiagonalization
