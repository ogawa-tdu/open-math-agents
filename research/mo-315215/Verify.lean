import JointDiagonalization
#print axioms JointDiagonalization.perturbedProjection_nonattainment
#print axioms JointDiagonalization.arbitrarilySmall_iff_isGLB_zero
#print axioms JointDiagonalization.perturbedProjection_similar_diagonal
#print axioms JointDiagonalization.perturbedProjection_not_normal
#print axioms JointDiagonalization.loss_scaleFirstCoordinate
#print axioms JointDiagonalization.hasMinimizer_iff_of_jointlyTriangularizable
#print axioms JointDiagonalization.arbitrarilySmall_iff_det_commutator_eq_zero
#print axioms JointDiagonalization.nonattainment_of_singular_commutator
#print axioms JointDiagonalization.positive_lower_bound_of_nonsingular_commutator
#print axioms JointDiagonalization.norm_det_commutator_le_loss
#print axioms JointDiagonalization.hasMinimizer_iff_nonsingular_commutator
#print axioms JointDiagonalization.jointlyTriangularizable_of_arbitrarilySmall
#print axioms JointDiagonalization.arbitrarilySmall_iff_jointlyTriangularizable
#print axioms JointDiagonalization.iInf_loss_eq_zero_iff_jointlyTriangularizable

namespace JointDiagonalization

/-- A noncommuting pair in a common upper triangular basis has zero infimum and no minimizer. -/
theorem zero_infimum_unattained_of_triangularizable {n : ℕ} {A B : Mat n}
    (ht : JointlyTriangularizable A B) (hn : ¬ Commute A B) :
    (⨅ V : BasisChange n, loss V A B) = 0 ∧ ¬ HasMinimizer A B :=
  ⟨(iInf_loss_eq_zero_iff_jointlyTriangularizable A B).mpr ht,
    not_hasMinimizer_of_arbitrarilySmall_of_not_commute
      (arbitrarilySmall_of_jointlyTriangularizable ht) hn⟩

#print axioms zero_infimum_unattained_of_triangularizable

end JointDiagonalization

namespace ReviewCounterexample171879

open JointDiagonalization

private noncomputable abbrev A := perturbedProjection 1
private noncomputable abbrev B := perturbedProjection (-1)

private theorem commutator_eq : A * B - B * A = (!![0, 2; 0, 0] : Mat 2) := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [A, B, perturbedProjection, Matrix.mul_fin_two]

private theorem classification_at_review_pair :
    ArbitrarilySmall A B ∧ ¬ HasMinimizer A B := by
  apply nonattainment_of_singular_commutator
  · rw [perturbedProjection_commute_iff]
    norm_num
  · rw [commutator_eq]
    norm_num [Matrix.det_fin_two]

#print axioms classification_at_review_pair

/-- Apply the arbitrary-dimensional corollary to the two matrices in the review. -/
private theorem review_pair_by_general_criterion :
    (⨅ V : BasisChange 2, loss V A B) = 0 ∧ ¬ HasMinimizer A B := by
  have upper (a : ℂ) : Upper (perturbedProjection a) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num [perturbedProjection] at *
  apply zero_infimum_unattained_of_triangularizable
  · exact ⟨1, by simpa [conjugate, A] using upper 1,
      by simpa [conjugate, B] using upper (-1)⟩
  · rw [perturbedProjection_commute_iff]
    norm_num

#print axioms review_pair_by_general_criterion

end ReviewCounterexample171879
