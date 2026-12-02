import JointDiagonalization.Basic

namespace JointDiagonalization

open scoped Matrix.Norms.Elementwise

/-- Rescaling an invertible intertwiner to entrywise supremum norm one
does not change either of the two intertwined matrices. -/
theorem exists_normalized_intertwiner (V : BasisChange 2) (A B : Mat 2) :
    ∃ P : Mat 2, ‖P‖ = 1 ∧ P * A = conjugate V A * P ∧ P * B = conjugate V B * P := by
  let s : ℂ := (‖(V : Mat 2)‖ : ℂ)⁻¹
  have hp : 0 < ‖(V : Mat 2)‖ := norm_pos_iff.mpr V.ne_zero
  refine ⟨s • (V : Mat 2), ?_, ?_, ?_⟩
  · simp [norm_smul, s, Complex.norm_real, hp.ne']
  · simp [conjugate, mul_assoc]
  · simp [conjugate, mul_assoc]

end JointDiagonalization
