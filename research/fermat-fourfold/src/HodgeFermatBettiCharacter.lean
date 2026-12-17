import HodgeFermatBetti

/-! # A nonzero complex character of the projective Pham presentation

Evaluation of all five variables at the same primitive cube root factors
through the projective norm relations. The class of the constant monomial
has value one. The calculation takes place on the rational presentation.
-/

namespace OMA.FermatFourfold.Pham

open scoped Kronecker

noncomputable section

private def weight (i : Binary) : ℂ := cubicRoot ^ i.val

private def tensorWeight {I J : Type} (a : I → ℂ) (b : J → ℂ) (p : I × J) : ℂ :=
  a p.1 * b p.2

/-- A monomial goes to the product of its five coordinate character values. -/
def monomialValue : Monomial → ℂ :=
  tensorWeight weight (tensorWeight weight (tensorWeight weight (tensorWeight weight weight)))

private def Evaluates {I : Type} [Fintype I] (v : I → ℂ) (A : Matrix I I ℚ) (z : ℂ) : Prop :=
  ∀ j, (∑ i, v i * (A i j : ℂ)) = z * v j

private theorem evaluates_tensor {I J : Type} [Fintype I] [Fintype J]
    {a : I → ℂ} {b : J → ℂ} {A : Matrix I I ℚ} {B : Matrix J J ℚ}
    {s t : ℂ} (ha : Evaluates a A s) (hb : Evaluates b B t) :
    Evaluates (tensorWeight a b) (A ⊗ₖ B) (s * t) := by
  rintro ⟨i, j⟩
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ x, ∑ y, (a x * (A x i : ℂ)) * (b y * (B y j : ℂ)) := by
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      simp only [tensorWeight, Matrix.kronecker_apply, Rat.cast_mul]
      ring
    _ = (∑ x, a x * (A x i : ℂ)) * (∑ y, b y * (B y j : ℂ)) := by
      rw [Finset.sum_mul]
      simp only [Finset.mul_sum]
    _ = _ := by rw [ha i, hb j]; unfold tensorWeight; ring

private theorem evaluates_rotation : Evaluates weight rotation cubicRoot := by
  intro j
  fin_cases j <;> norm_num [weight, rotation, Fin.sum_univ_two]
  linear_combination -cubicRoot_character

private theorem evaluates_rotationSq : Evaluates weight rotationSq (cubicRoot ^ 2) := by
  have hthree := primitive_cubicRoot.pow_eq_one
  intro j
  fin_cases j <;> norm_num [weight, rotationSq, Fin.sum_univ_two] <;>
    first | linear_combination -cubicRoot_character | linear_combination -hthree

private theorem evaluates_five {A : Matrix Binary Binary ℚ} {z : ℂ} (h : Evaluates weight A z) :
    Evaluates monomialValue (fiveFactors A) (z ^ 5) := by
  rw [show z ^ 5 = z * (z * (z * (z * z))) by ring]
  exact evaluates_tensor h (evaluates_tensor h (evaluates_tensor h (evaluates_tensor h h)))

private def affineEvaluation : AffineModule →ₗ[ℚ] ℂ :=
  ∑ j : Monomial, (LinearMap.proj j : AffineModule →ₗ[ℚ] ℚ).smulRight (monomialValue j)

private theorem eval_sum (x : AffineModule) :
    affineEvaluation x = ∑ j, monomialValue j * (x j : ℂ) := by
  simp [affineEvaluation, LinearMap.sum_apply, Rat.smul_def, mul_comm]

private theorem eval_matrix {A : Matrix Monomial Monomial ℚ} {z : ℂ}
    (h : Evaluates monomialValue A z) (x : AffineModule) :
    affineEvaluation (A.toLin' x) = z * affineEvaluation x := by
  simp only [eval_sum, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Rat.cast_sum, Rat.cast_mul,
    Finset.mul_sum]
  calc
    _ = ∑ j, ∑ i, (monomialValue i * (A i j : ℂ)) * (x j : ℂ) := by
      rw [Finset.sum_comm]
      simp only [mul_assoc]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.sum_mul, h]
      ring

private theorem kills_norm : normRelations ≤ LinearMap.ker affineEvaluation := by
  rintro _ ⟨x, rfl⟩
  change affineEvaluation (normProjector.toLin' x) = 0
  have h₁ := eval_matrix (evaluates_five evaluates_rotation) x
  have h₂ := eval_matrix (evaluates_five evaluates_rotationSq) x
  have h5 : cubicRoot ^ 5 = cubicRoot ^ 2 := by
    rw [show (5 : ℕ) = 3 + 2 by decide, pow_add, primitive_cubicRoot.pow_eq_one, one_mul]
  have h10 : (cubicRoot ^ 2) ^ 5 = cubicRoot := by
    rw [← pow_mul, show (2 * 5 : ℕ) = 3 * 3 + 1 by decide, pow_add, pow_mul,
      primitive_cubicRoot.pow_eq_one, one_pow, one_mul, pow_one]
  rw [h5] at h₁
  rw [h10] at h₂
  simp only [normProjector, map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply,
    Matrix.toLin'_one, LinearMap.id_apply, h₁, h₂]
  have e : affineEvaluation x + cubicRoot ^ 2 * affineEvaluation x + cubicRoot * affineEvaluation x = 0 := by
    linear_combination affineEvaluation x * cubicRoot_character
  rw [e, smul_zero]

/-- The all-equal nontrivial character, evaluated on the projective quotient. -/
def character : ProjectiveModule →ₗ[ℚ] ℂ := normRelations.liftQ affineEvaluation kills_norm

/-- The projective Pham generator represented by the constant monomial. -/
def generator : ProjectiveModule :=
  normRelations.mkQ (Pi.single (0, 0, 0, 0, 0) 1)

@[simp] theorem character_monomial (j : Monomial) :
    character (normRelations.mkQ (Pi.single j 1)) = monomialValue j := by
  change affineEvaluation (Pi.single j 1) = _
  rw [eval_sum]
  classical
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb
    simp [Pi.single_eq_of_ne hb]
  · simp

@[simp] theorem character_generator : character generator = 1 := by
  rw [generator, character_monomial]
  simp [monomialValue, tensorWeight, weight]

@[simp] theorem monomialValue_first : monomialValue (1, 0, 0, 0, 0) = cubicRoot := by
  simp [monomialValue, tensorWeight, weight]

theorem character_ne_zero : character ≠ 0 := by
  intro h
  have hv := character_generator
  rw [h, LinearMap.zero_apply] at hv
  exact zero_ne_one hv

private abbrev LastFour := Binary × Binary × Binary × Binary

/-- On a lift of a projective class, rotating the first monomial variable multiplies
the character by the specified primitive cube root. -/
theorem character_first_rotation (x : AffineModule) :
    character (normRelations.mkQ ((rotation ⊗ₖ (1 : Matrix LastFour LastFour ℚ)).toLin' x)) =
      cubicRoot * character (normRelations.mkQ x) := by
  let v := tensorWeight weight (tensorWeight weight (tensorWeight weight weight))
  have hid : Evaluates v 1 1 := by
    intro j
    classical
    simp [Matrix.one_apply, apply_ite (fun r : ℚ => (r : ℂ)), mul_ite]
  change affineEvaluation _ = cubicRoot * affineEvaluation x
  apply eval_matrix
  simpa [monomialValue, v] using evaluates_tensor evaluates_rotation hid

end
end OMA.FermatFourfold.Pham
