import JointDiagonalization.DiagonalLimit
import JointDiagonalization.LimitSolvable
import JointDiagonalization.LieFlag
import JointDiagonalization.Triangular

/-! Zero infimum of the simultaneous similarity loss in every complex dimension. -/

namespace JointDiagonalization

variable {n : ℕ} {A B : Mat n}

attribute [local instance 100] LieRing.ofAssociativeRing

/-- If one can make both off-diagonal Frobenius norms arbitrarily small in a common
basis, there is a common basis in which both matrices are upper triangular. -/
theorem jointlyTriangularizable_of_arbitrarilySmall (h : ArbitrarilySmall A B) :
    JointlyTriangularizable A B := by
  obtain ⟨V, X, Y, hX, hY, hA, hB⟩ := exists_diagonal_limit h
  obtain ⟨L, hL, hAL, hBL⟩ := exists_solvable_of_diagonal_limit V hX hY hA hB
  let := hL
  exact jointlyTriangularizable_of_solvable L hAL hBL

theorem arbitrarilySmall_iff_jointlyTriangularizable :
    ArbitrarilySmall A B ↔ JointlyTriangularizable A B :=
  ⟨jointlyTriangularizable_of_arbitrarilySmall, arbitrarilySmall_of_jointlyTriangularizable⟩

/-- The infimum over all common invertible changes of basis is zero exactly when the
complex matrix pair is simultaneously triangularizable. This includes dimension zero. -/
theorem iInf_loss_eq_zero_iff_jointlyTriangularizable (A B : Mat n) :
    (⨅ V : BasisChange n, loss V A B) = 0 ↔ JointlyTriangularizable A B := by
  have h₀ : BddBelow (Set.range (fun V : BasisChange n => loss V A B)) :=
    ⟨0, by rintro _ ⟨V, rfl⟩; exact loss_nonneg V A B⟩
  have h := isGLB_csInf (Set.range_nonempty (fun V : BasisChange n => loss V A B)) h₀
  change IsGLB _ (⨅ V : BasisChange n, loss V A B) at h
  rw [← arbitrarilySmall_iff_jointlyTriangularizable, arbitrarilySmall_iff_isGLB_zero]
  exact ⟨fun e => e ▸ h, fun hzero => h.unique hzero⟩

end JointDiagonalization
