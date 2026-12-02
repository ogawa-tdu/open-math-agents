import JointDiagonalization.Basic

/-! # A nonattained joint diagonalization objective in dimension two -/

namespace JointDiagonalization

noncomputable section

/-- An upper triangular perturbation of `diag(0,1)`. -/
def perturbedProjection (a : ℂ) : Mat 2 :=
  !![0, a; 0, 1]

/-- The two projections commute only when their perturbations coincide. -/
theorem perturbedProjection_commute_iff (a b : ℂ) :
    Commute (perturbedProjection a) (perturbedProjection b) ↔ a = b := by
  constructor
  · intro h
    have he := congrArg (fun M : Mat 2 => M 0 1) h.eq
    simpa [perturbedProjection, Matrix.mul_fin_two] using he
  · rintro rfl
    exact Commute.refl _

/-- Every nonzero perturbation fails to commute with its conjugate transpose. -/
theorem perturbedProjection_not_normal {a : ℂ} (ha : a ≠ 0) :
    ¬ IsStarNormal (perturbedProjection a) := by
  intro h
  have he := congrArg (fun M : Mat 2 => M 0 1) (star_comm_self' (perturbedProjection a))
  apply ha
  simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, perturbedProjection] using he.symm

private def shear (a : ℂ) : BasisChange 2 where
  val := !![1, a; 0, 1]
  inv := !![1, -a; 0, 1]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp

/-- Every perturbation is individually similar to the same diagonal matrix. -/
theorem perturbedProjection_similar_diagonal (a : ℂ) :
    ∃ V : BasisChange 2, conjugate V (perturbedProjection a) = Matrix.diagonal ![0, 1] := by
  refine ⟨shear (-a), ?_⟩
  change !![1, -a; 0, 1] * !![0, a; 0, 1] * !![1, - -a; 0, 1] = _
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]

/-- The common change of basis `diag(t,1)`, invertible whenever `t ≠ 0`. -/
def scaleFirstCoordinate (t : ℂ) (ht : t ≠ 0) : BasisChange 2 where
  val := !![t, 0; 0, 1]
  inv := !![t⁻¹, 0; 0, 1]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ht]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ht]

theorem conjugate_scaleFirstCoordinate (a t : ℂ) (ht : t ≠ 0) :
    conjugate (scaleFirstCoordinate t ht) (perturbedProjection a) =
      perturbedProjection (t * a) := by
  change !![t, 0; 0, 1] * !![0, a; 0, 1] * !![t⁻¹, 0; 0, 1] = _
  simp [perturbedProjection]

theorem offEnergy_perturbedProjection (a : ℂ) :
    offEnergy (perturbedProjection a) = ‖a‖ ^ 2 := by
  simp [offEnergy, perturbedProjection, Fin.sum_univ_two]

/-- Along this common basis change, the original (unsquared) loss is exactly linear in `‖t‖`. -/
theorem loss_scaleFirstCoordinate (a b t : ℂ) (ht : t ≠ 0) :
    loss (scaleFirstCoordinate t ht) (perturbedProjection a) (perturbedProjection b) =
      ‖t‖ * (‖a‖ + ‖b‖) := by
  simp only [loss, conjugate_scaleFirstCoordinate, offEnergy_perturbedProjection,
    Real.sqrt_sq (norm_nonneg _)]
  simp [mul_add]

theorem perturbedProjection_arbitrarilySmall (a b : ℂ) :
    ArbitrarilySmall (perturbedProjection a) (perturbedProjection b) := by
  intro ε hε
  let t : ℝ := ε / (‖a‖ + ‖b‖ + 1)
  have ht : 0 < t := by dsimp [t]; positivity
  have hmul : t * (‖a‖ + ‖b‖ + 1) = ε := by
    exact div_mul_cancel₀ _ (by positivity)
  refine ⟨scaleFirstCoordinate t (Complex.ofReal_ne_zero.mpr ht.ne'), ?_⟩
  rw [loss_scaleFirstCoordinate, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
  linarith [mul_add t (‖a‖ + ‖b‖) 1]

/-- Distinct perturbations have infimum zero and no invertible minimizing basis. -/
theorem perturbedProjection_nonattainment {a b : ℂ} (hab : a ≠ b) :
    ArbitrarilySmall (perturbedProjection a) (perturbedProjection b) ∧
      ¬ HasMinimizer (perturbedProjection a) (perturbedProjection b) := by
  have h := perturbedProjection_arbitrarilySmall a b
  exact ⟨h, not_hasMinimizer_of_arbitrarilySmall_of_not_commute h
    (fun hc => hab ((perturbedProjection_commute_iff a b).mp hc))⟩

end

end JointDiagonalization
