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

end ReviewCounterexample171879
