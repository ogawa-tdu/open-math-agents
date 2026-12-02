import JointDiagonalization.Attainment
import JointDiagonalization.CommonLine
import JointDiagonalization.Example
import JointDiagonalization.Obstruction
import JointDiagonalization.Triangular
import JointDiagonalization.ZeroInfimum

namespace JointDiagonalization

/-- In dimension two, the determinant of the commutator decides whether a
noncommuting pair can have arbitrarily small off-diagonal Frobenius residual. -/
theorem arbitrarilySmall_iff_det_commutator_eq_zero {A B : Mat 2} (hn : ¬ Commute A B) :
    ArbitrarilySmall A B ↔ (A * B - B * A).det = 0 := by
  exact ⟨det_commutator_eq_zero_of_arbitrarilySmall A B, fun hd =>
    arbitrarilySmall_of_jointlyTriangularizable
      (jointlyTriangularizable_of_det_commutator_eq_zero hn hd)⟩

/-- A singular commutator of a noncommuting pair gives a zero infimum
with no optimizing basis. -/
theorem nonattainment_of_singular_commutator {A B : Mat 2}
    (hn : ¬ Commute A B) (hd : (A * B - B * A).det = 0) :
    ArbitrarilySmall A B ∧ ¬ HasMinimizer A B := by
  have h := (arbitrarilySmall_iff_det_commutator_eq_zero hn).mpr hd
  exact ⟨h, not_hasMinimizer_of_arbitrarilySmall_of_not_commute h hn⟩

/-- An invertible commutator yields one positive lower bound valid for every basis. -/
theorem positive_lower_bound_of_nonsingular_commutator {A B : Mat 2}
    (hd : (A * B - B * A).det ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ V : BasisChange 2, c ≤ loss V A B := by
  have h : ¬ ArbitrarilySmall A B := fun hsmall =>
    hd (det_commutator_eq_zero_of_arbitrarilySmall A B hsmall)
  simpa [ArbitrarilySmall] using h

/-- Complete existence criterion for the noncommuting two-by-two problem. -/
theorem hasMinimizer_iff_nonsingular_commutator {A B : Mat 2} (hn : ¬ Commute A B) :
    HasMinimizer A B ↔ (A * B - B * A).det ≠ 0 := by
  exact ⟨fun hmin hd => (nonattainment_of_singular_commutator hn hd).2 hmin,
    hasMinimizer_of_nonsingular_commutator⟩

end JointDiagonalization
