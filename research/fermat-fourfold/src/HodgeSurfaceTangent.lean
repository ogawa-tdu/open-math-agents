import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.RootsOfUnity.Complex

/-! # Off-diagonal four-forms on a complex surface

Unit scalars act with real determinant one on a complex tangent plane. Thus their
action fixes every real alternating four-form on it, including those with complex
values. A nontrivial circle weight on such a form forces the form to vanish.
-/

namespace OMA.HodgeSurfaceTangent

private abbrev Plane := Fin 2 → ℂ

private theorem rotate_real (A : Plane [⋀^Fin 4]→ₗ[ℝ] ℝ) (z : ℂ)
    (hz : ‖z‖ = 1) (v : Fin 4 → Plane) : A (fun j => z • v j) = A v := by
  let B := Module.finBasisOfFinrankEq ℝ Plane (n := 4)
    (by simp [Plane, Module.finrank_pi_fintype, Complex.finrank_real_complex])
  let T := (z • (LinearMap.id : Plane →ₗ[ℂ] Plane)).restrictScalars ℝ
  have hT : LinearMap.det T = 1 := by
    dsimp only [T]
    rw [LinearMap.det_restrictScalars, LinearMap.det_smul, LinearMap.det_id, mul_one,
      Algebra.norm_complex_eq]
    change Complex.normSq (z ^ _) = 1
    rw [Complex.normSq_eq_norm_sq, norm_pow, hz]
    simp
  change A (T ∘ v) = A v
  rw [A.eq_smul_basis_det B]
  simp [B.det_comp, hT]

/-- Simultaneous rotation of the four inputs fixes a complex-valued real top form. -/
theorem rotate (A : (Fin 2 → ℂ) [⋀^Fin 4]→L[ℝ] ℂ) (z : ℂ)
    (hz : ‖z‖ = 1) (v : Fin 4 → Fin 2 → ℂ) : A (fun j => z • v j) = A v := by
  apply Complex.ext
  · exact rotate_real (Complex.reCLM.toLinearMap.compAlternatingMap A.toAlternatingMap) z hz v
  · exact rotate_real (Complex.imCLM.toLinearMap.compAlternatingMap A.toAlternatingMap) z hz v

/-- A degree-four form of off-diagonal type restricts to zero on a complex tangent plane. -/
theorem eq_zero_of_offDiagonal {a b : ℕ} (hab : a + b = 4) (hne : a ≠ b)
    (A : (Fin 2 → ℂ) [⋀^Fin 4]→L[ℝ] ℂ)
    (hA : ∀ z : ℂ, ‖z‖ = 1 → ∀ v : Fin 4 → Fin 2 → ℂ,
      A (fun j => z • v j) = (z ^ a * (star z) ^ b) * A v) : A = 0 := by
  let z : ℂ := Complex.exp (2 * Real.pi * Complex.I / 8)
  have hz : IsPrimitiveRoot z 8 := Complex.isPrimitiveRoot_exp 8 (by decide)
  have hnorm := hz.norm'_eq_one (by decide)
  have hstar : star z * z = 1 := by
    change (starRingEnd ℂ) z * z = 1
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hnorm]
    norm_num
  have hweight : z ^ a * (star z) ^ b ≠ 1 := by
    intro heq
    apply hne (hz.pow_inj (by omega) (by omega) ?_)
    calc
      z ^ a = z ^ a * (star z * z) ^ b := by rw [hstar]; simp
      _ = (z ^ a * (star z) ^ b) * z ^ b := by rw [mul_pow, mul_assoc]
      _ = z ^ b := by rw [heq, one_mul]
  ext v
  have h := hA z hnorm v
  rw [rotate A z hnorm v] at h
  exact (mul_eq_zero.mp (show (1 - z ^ a * (star z) ^ b) * A v = 0 by
    rw [sub_mul, one_mul, sub_eq_zero]; exact h)).resolve_left (sub_ne_zero.mpr hweight.symm)

end OMA.HodgeSurfaceTangent
