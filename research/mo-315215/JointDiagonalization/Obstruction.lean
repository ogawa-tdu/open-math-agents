import JointDiagonalization.Basic

/-! A nonzero commutator determinant obstructs arbitrarily small residual in dimension two. -/

namespace JointDiagonalization

noncomputable section

private abbrev Two := Mat 2

/-- The discriminant of the characteristic polynomial of a two by two matrix. -/
def spectralDiscriminant (A : Mat 2) : ℂ := A.trace ^ 2 - 4 * A.det

/-- The polarization of the spectral discriminant, with the factor two removed. -/
def mixedDiscriminant (A B : Mat 2) : ℂ := 2 * (A * B).trace - A.trace * B.trace

/-- An identity involving the two individual discriminants, their polarization and the four
off-diagonal entries. All three coefficients are invariant under simultaneous similarity. -/
theorem det_commutator_off_identity (A B : Mat 2) :
    (A * B - B * A).det =
      spectralDiscriminant A * (B 0 1 * B 1 0) + spectralDiscriminant B * (A 0 1 * A 1 0) -
      mixedDiscriminant A B * (A 0 1 * B 1 0 + A 1 0 * B 0 1) +
      (A 0 1 * B 1 0 - A 1 0 * B 0 1) ^ 2 := by
  simp [spectralDiscriminant, mixedDiscriminant, Matrix.det_fin_two, Matrix.trace,
    Matrix.diag, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two]
  ring

private theorem det_conjugate (V : BasisChange 2) (A : Two) :
    (conjugate V A).det = A.det := by
  have hdet := congrArg Matrix.det (Units.inv_mul V)
  simp only [Matrix.det_mul, Matrix.det_one] at hdet
  simp only [conjugate, Matrix.det_mul]
  rw [mul_comm _ A.det, mul_assoc, mul_comm (V : Two).det, hdet, mul_one]

private theorem trace_conjugate (V : BasisChange 2) (A : Two) :
    (conjugate V A).trace = A.trace := by
  rw [conjugate, Matrix.trace_mul_cycle]
  simp

private theorem mixed_conjugate (V : BasisChange 2) (A B : Two) :
    mixedDiscriminant (conjugate V A) (conjugate V B) = mixedDiscriminant A B := by
  have h : conjugate V A * conjugate V B = conjugate V (A * B) := by simp [conjugate, mul_assoc]
  simp only [mixedDiscriminant, h, trace_conjugate]

private theorem commutator_conjugate (V : BasisChange 2) (A B : Two) :
    conjugate V A * conjugate V B - conjugate V B * conjugate V A =
      conjugate V (A * B - B * A) := by
  simp [conjugate, mul_sub, sub_mul, mul_assoc]

private theorem offEntryBounds (A : Two) :
    ‖A 0 1‖ ≤ Real.sqrt (offEnergy A) ∧ ‖A 1 0‖ ≤ Real.sqrt (offEnergy A) := by
  have hs := Real.sq_sqrt (offEnergy_nonneg A)
  have hn := Real.sqrt_nonneg (offEnergy A)
  have he : offEnergy A = ‖A 0 1‖ ^ 2 + ‖A 1 0‖ ^ 2 := by
    simp [offEnergy, Fin.sum_univ_two]
  rw [he] at hs hn ⊢
  constructor <;> nlinarith [sq_nonneg ‖A 0 1‖, sq_nonneg ‖A 1 0‖]

private theorem norm_three_terms (u v w : ℂ) : ‖u + v - w‖ ≤ ‖u‖ + ‖v‖ + ‖w‖ :=
  (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)

private theorem bound_off_polynomial (a b g p q r s : ℂ) {R : ℝ} (hn : 0 ≤ R)
    (hp : ‖p‖ ≤ R) (hq : ‖q‖ ≤ R) (hr : ‖r‖ ≤ R) (hs : ‖s‖ ≤ R) :
    ‖a * (r*s) + b * (p*q) - g * (p*s + q*r) + (p*s-q*r)^2‖ ≤
      (‖a‖ + ‖b‖ + 2 * ‖g‖) * R^2 + 4 * R^4 := by
  have hprod {x y : ℂ} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) : ‖x*y‖ ≤ R^2 := by
    rw [norm_mul, pow_two]
    exact mul_le_mul hx hy (norm_nonneg _) hn
  have hplus : ‖p*s + q*r‖ ≤ 2 * R^2 := by
    calc _ ≤ ‖p*s‖ + ‖q*r‖ := norm_add_le _ _
         _ ≤ R^2 + R^2 := add_le_add (hprod hp hs) (hprod hq hr)
         _ = _ := (two_mul _).symm
  have hminus : ‖p*s - q*r‖ ≤ 2 * R^2 := by
    calc _ ≤ ‖p*s‖ + ‖q*r‖ := norm_sub_le _ _
         _ ≤ R^2 + R^2 := add_le_add (hprod hp hs) (hprod hq hr)
         _ = _ := (two_mul _).symm
  calc
    _ ≤ (‖a * (r*s)‖ + ‖b * (p*q)‖ + ‖g * (p*s+q*r)‖) + ‖(p*s-q*r)^2‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_three_terms _ _ _) le_rfl)
    _ ≤ ‖a‖ * R^2 + ‖b‖ * R^2 + ‖g‖ * (2 * R^2) + (2 * R^2)^2 := by
      rw [norm_mul a, norm_mul b, norm_mul g, norm_pow]
      gcongr
      · exact hprod hr hs
      · exact hprod hp hq
    _ = _ := by ring

/-- Every change of basis obeys a residual bound determined by the original matrices alone. -/
theorem norm_det_commutator_le_loss (A B : Mat 2) (V : BasisChange 2) :
    ‖(A * B - B * A).det‖ ≤
      (‖spectralDiscriminant A‖ + ‖spectralDiscriminant B‖ + 2 * ‖mixedDiscriminant A B‖) *
        loss V A B ^ 2 + 4 * loss V A B ^ 4 := by
  let X := conjugate V A
  let Y := conjugate V B
  have ha : Real.sqrt (offEnergy X) ≤ loss V A B :=
    le_add_of_nonneg_right (Real.sqrt_nonneg _)
  have hb : Real.sqrt (offEnergy Y) ≤ loss V A B :=
    le_add_of_nonneg_left (Real.sqrt_nonneg _)
  obtain ⟨hp, hq⟩ := offEntryBounds X
  obtain ⟨hr, hs⟩ := offEntryBounds Y
  have H := bound_off_polynomial (spectralDiscriminant X) (spectralDiscriminant Y)
    (mixedDiscriminant X Y) _ _ _ _ (loss_nonneg V A B)
    (hp.trans ha) (hq.trans ha) (hr.trans hb) (hs.trans hb)
  rw [← det_commutator_off_identity] at H
  simpa only [X, Y, commutator_conjugate, det_conjugate, mixed_conjugate,
    spectralDiscriminant, trace_conjugate] using H

/-- For a complex pair in dimension two, arbitrarily small loss forces a singular commutator. -/
theorem det_commutator_eq_zero_of_arbitrarilySmall (A B : Mat 2) (h : ArbitrarilySmall A B) :
    (A * B - B * A).det = 0 := by
  by_contra hn
  let c := ‖spectralDiscriminant A‖ + ‖spectralDiscriminant B‖ + 2 * ‖mixedDiscriminant A B‖
  have hc : ContinuousAt (fun t : ℝ => c * t^2 + 4 * t^4) 0 := by fun_prop
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp hc _ (norm_pos_iff.mpr hn)
  obtain ⟨V, hv⟩ := h δ hδ
  have hd : dist (loss V A B) 0 < δ := by simpa [abs_of_nonneg (loss_nonneg V A B)] using hv
  have hh := hclose hd
  have hval : 0 ≤ c * loss V A B ^ 2 + 4 * loss V A B ^ 4 := by dsimp [c]; positivity
  simp [abs_of_nonneg hval] at hh
  exact (not_lt_of_ge (norm_det_commutator_le_loss A B V)) hh

end
end JointDiagonalization
