import JointDiagonalization.Basic

/-! A nonzero intertwiner out of an irreducible complex matrix pair in dimension two. -/

namespace JointDiagonalization

private theorem rankOneMinor {P : Mat 2} (h : P.det = 0) (i j k l : Fin 2) :
    P i j * P k l = P k j * P i l := by
  rw [Matrix.det_fin_two] at h
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> try ring1
  · change P 0 0 * P 1 1 = P 1 0 * P 0 1
    linear_combination h
  · change P 0 1 * P 1 0 = P 1 1 * P 0 0
    linear_combination -h
  · change P 1 0 * P 0 1 = P 0 0 * P 1 1
    linear_combination -h
  · change P 1 1 * P 0 0 = P 0 1 * P 1 0
    linear_combination h

/-- A product which factors through a singular `P` on both sides is a scalar multiple of `P`,
after clearing the denominator given by a pivot. -/
private theorem pivot_smul_mul {P A X : Mat 2} (hp : P.det = 0) (hA : P * A = X * P)
    (i j : Fin 2) : P i j • (P * A) = (P * A) i j • P := by
  ext k l
  simp only [Matrix.smul_apply, smul_eq_mul]
  calc
    P i j * (P * A) k l = P k j * (P * A) i l := by
      simp only [Matrix.mul_apply, Fin.sum_univ_two, mul_add, ← mul_assoc]
      rw [rankOneMinor hp i j k 0, rankOneMinor hp i j k 1]
    _ = (P * A) i j * P k l := by
      rw [hA]
      simp only [Matrix.mul_apply, Fin.sum_univ_two, mul_add, add_mul]
      linear_combination X i 0 * rankOneMinor hp k j 0 l + X i 1 * rankOneMinor hp k j 1 l

/-- If the commutator of `A,B` is invertible, a nonzero common intertwiner is invertible. -/
theorem isUnit_of_intertwines {A B P X Y : Mat 2} (hd : (A * B - B * A).det ≠ 0)
    (hp : P ≠ 0) (hA : P * A = X * P) (hB : P * B = Y * P) : IsUnit P := by
  by_contra hnu
  have hdet : P.det = 0 := by
    simpa only [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] using hnu
  obtain ⟨i, j, hpij⟩ : ∃ i j, P i j ≠ 0 := by
    by_contra! hall
    exact hp (Matrix.ext hall)
  have ha := pivot_smul_mul hdet hA i j
  have hb := pivot_smul_mul hdet hB i j
  have hAB : (P i j * P i j) • ((P * A) * B) = ((P * A) i j * (P * B) i j) • P := by
    rw [mul_smul, ← Matrix.smul_mul, ha, Matrix.smul_mul, smul_comm, hb, mul_smul]
  have hBA : (P i j * P i j) • ((P * B) * A) = ((P * B) i j * (P * A) i j) • P := by
    rw [mul_smul, ← Matrix.smul_mul, hb, Matrix.smul_mul, smul_comm, ha, mul_smul]
  have hvan : P * (A * B - B * A) = 0 := by
    have hs : (P i j * P i j) • (P * (A * B - B * A)) = 0 := by
      rw [mul_sub, ← mul_assoc, ← mul_assoc, smul_sub, hAB, hBA,
        mul_comm ((P * A) i j), sub_self]
    exact (smul_eq_zero.mp hs).resolve_left (mul_ne_zero hpij hpij)
  have hu : IsUnit (A * B - B * A) := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd)
  obtain ⟨U, hU⟩ := hu
  rw [← hU] at hvan
  have hc := congrArg (fun M : Mat 2 => M * (↑U⁻¹ : Mat 2)) hvan
  exact hp (by simpa [mul_assoc] using hc)

end JointDiagonalization
