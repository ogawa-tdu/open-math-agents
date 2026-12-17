import HodgeFermatResidueTube
import HodgeFermatResidueJacobian

/-! # The homogeneous residue integrand and its Jacobian character

A coordinate rotation fixes the defining cubic and multiplies the homogeneous
volume numerator by its determinant. This explains the one-unit shift between
the character of a polynomial numerator and that of the rational five-form.
-/

namespace OMA.FermatFourfold.Pham
open MvPolynomial
noncomputable section

private def coordinateScale (i j : Fin 6) : ℂ := if j = i then cubicRoot else 1

def rotateLift (i : Fin 6) (z : Fin 6 → ℂ) : Fin 6 → ℂ :=
  fun j => coordinateScale i j * z j

theorem fermatValue_rotateLift (i : Fin 6) (z : Fin 6 → ℂ) :
    fermatValue (rotateLift i z) = fermatValue z := by
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : j = i <;> simp [rotateLift, coordinateScale, h, mul_pow, primitive_cubicRoot.pow_eq_one]

private theorem det_rotateLift (i : Fin 6) (z : Fin 6 → ℂ) (v : Fin 5 → Fin 6 → ℂ) :
    Matrix.det (Matrix.vecCons (rotateLift i z) (fun k => rotateLift i (v k))) =
      cubicRoot * Matrix.det (Matrix.vecCons z v) := by
  let A : Matrix (Fin 6) (Fin 6) ℂ := Matrix.vecCons z v
  have hm : Matrix.vecCons (rotateLift i z) (fun k => rotateLift i (v k)) =
      Matrix.of (fun k j => coordinateScale i j * A k j) := by
    funext k j
    cases k using Fin.cases <;> rfl
  calc
    _ = (Matrix.of fun k j => coordinateScale i j * A k j).det := congrArg Matrix.det hm
    _ = (∏ j, coordinateScale i j) * A.det := Matrix.det_mul_row _ _
    _ = _ := by simp [coordinateScale, A]

theorem doublePole_coordinate_character (i : Fin 6) (z : Fin 6 → ℂ) (v : Fin 5 → Fin 6 → ℂ) :
    doublePole (rotateLift i z) (fun k => rotateLift i (v k)) = cubicRoot * doublePole z v := by
  rw [doublePole, doublePole, det_rotateLift, fermatValue_rotateLift, mul_div_assoc]

private theorem rotation_evaluation (i : Fin 6) (p : Jacobian.Poly) (z : Fin 6 → ℂ) :
    eval (rotateLift i z) p = eval z (Jacobian.rotation i p) := by
  have he : eval (rotateLift i z) = (eval z).comp (Jacobian.rotation i).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [Jacobian.rotation]
    · intro j
      simp [rotateLift, coordinateScale, Jacobian.rotation]
  exact RingHom.congr_fun he p

/-- The numerator action on the projective rational differential includes the
determinant character from Ω. -/
def projectiveNumeratorAction (i : Fin 6) (p : Jacobian.Poly) : Jacobian.Poly :=
  C cubicRoot * Jacobian.rotation i p

/-- The numerator action is realized on the actual homogeneous rational expression. -/
theorem projectiveNumeratorAction_eval (i : Fin 6) (p : Jacobian.Poly) (z : Fin 6 → ℂ)
    (v : Fin 5 → Fin 6 → ℂ) :
    eval (rotateLift i z) p * doublePole (rotateLift i z) (fun k => rotateLift i (v k)) =
      eval z (projectiveNumeratorAction i p) * doublePole z v := by
  rw [doublePole_coordinate_character, rotation_evaluation, projectiveNumeratorAction,
    map_mul, eval_C]
  ring

/-- A homogeneous rational five-form with polynomial factor and arbitrary pole order. -/
def poleIntegrand (k : ℕ) (p : Jacobian.Poly) (z : Fin 6 → ℂ) (v : Fin 5 → Fin 6 → ℂ) : ℂ :=
  eval z p * Matrix.det (Matrix.vecCons z v) / fermatValue z ^ k

theorem poleIntegrand_coordinate_action (k : ℕ) (i : Fin 6) (p : Jacobian.Poly)
    (z : Fin 6 → ℂ) (v : Fin 5 → Fin 6 → ℂ) :
    poleIntegrand k p (rotateLift i z) (fun j => rotateLift i (v j)) =
      poleIntegrand k (projectiveNumeratorAction i p) z v := by
  simp only [poleIntegrand, rotation_evaluation, det_rotateLift, fermatValue_rotateLift,
    projectiveNumeratorAction, map_mul, eval_C]
  ring

/-- The simultaneous all-ones eigencondition in the Jacobian quotient of the rational form
is precisely that its numerator class is constant. -/
theorem projective_allOnes_iff_constant (p : Jacobian.Poly) :
    (∀ i, Ideal.Quotient.mk Jacobian.ideal (projectiveNumeratorAction i p) =
      Ideal.Quotient.mk Jacobian.ideal (C cubicRoot * p)) ↔
    Ideal.Quotient.mk Jacobian.ideal p = Ideal.Quotient.mk Jacobian.ideal (C (coeff 0 p)) := by
  rw [← Jacobian.invariant_iff_constant]
  apply forall_congr'
  intro i
  rw [Jacobian.quotient_eq_iff, Jacobian.quotient_eq_iff]
  simp only [projectiveNumeratorAction, coeff_C_mul,
    mul_right_inj' (primitive_cubicRoot.ne_zero (by decide))]

/-- In the residue grading the all-ones character occurs only at the double pole
with constant numerator and Griffiths indices `(5-k,k-1) = (3,1)`. -/
theorem allOnes_residue_indices {p : Jacobian.Poly} {degree k : ℕ}
    (hp : p.IsHomogeneous degree) (hdegree : degree + 6 = 3 * k)
    (heigen : ∀ i, Ideal.Quotient.mk Jacobian.ideal (projectiveNumeratorAction i p) =
      Ideal.Quotient.mk Jacobian.ideal (C cubicRoot * p))
    (hn : Ideal.Quotient.mk Jacobian.ideal p ≠ 0) :
    degree = 0 ∧ k = 2 ∧ (5-k, k-1) = (3,1) := by
  have h := (Jacobian.invariant_iff_constant p).mpr ((projective_allOnes_iff_constant p).mp heigen)
  obtain ⟨hd, hk⟩ := Jacobian.nonzero_invariant_pole_order hp hdegree h hn
  exact ⟨hd, hk, by subst k; decide⟩

end
end OMA.FermatFourfold.Pham
