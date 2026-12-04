import HodgeFermatIntegralPlaneSaturation

/-! The exact denominator of the auxiliary incidence inverse and the geometric bound it implies. -/
namespace OMA.FermatFourfold.Pham
open OMA.HodgeFourCycles OMA.IntegralSingular
open Matrix
noncomputable section

/-- Rows are indexed by Yang–Yu planes and columns by auxiliary planes.
Both product identities below check every entry of this certificate. -/
def nineIncidenceInverse : Matrix (Fin 21) (Fin 21) ℤ :=
  !![-4, 9, 1, 4, -10, -10, -19, -12, -2, 9, 7, 0, 8, 12, -8, -8, -4, -5, 23, -4, 13;
     -8, 30, 2, 8, -20, -32, -38, -24, 8, 9, 23, -15, 10, 39, -31, -10, -14, -16, 58, -20, 32;
     -5, 39, -1, 5, -17, -38, -44, -33, 5, 9, 29, -15, 13, 48, -34, -13, -20, -19, 70, -26, 38;
     7, -15, -4, -7, 22, 19, 13, 12, -7, -9, -1, 3, 7, -15, 17, 2, 1, 5, -26, 4, -19;
     4, -3, -1, -4, 1, 4, 1, 3, -1, 0, 2, -3, -2, 0, -4, 2, 1, 2, 1, -2, -1;
     -3, 21, 3, 3, -21, -24, -21, -18, 6, 9, 12, -6, 0, 24, -21, 0, -9, -12, 36, -15, 27;
     -1, 3, -2, 1, 2, -1, -7, 6, -2, 0, 4, -6, 5, 9, -8, -5, 2, -5, 11, -4, -2;
     4, -21, -1, -4, 10, 22, 28, 12, -1, -9, -16, 15, -11, -27, 23, 11, 10, 11, -44, 16, -19;
     -3, 27, 3, 3, -21, -30, -30, -27, 3, 9, 21, -9, 6, 36, -24, -6, -12, -15, 51, -21, 30;
     8, -24, -2, -8, 20, 26, 29, 24, -2, -9, -14, 3, -4, -27, 19, 4, 11, 13, -43, 14, -29;
     -2, 36, -4, 2, -14, -32, -32, -24, 8, 0, 26, -18, 4, 42, -31, -4, -11, -16, 52, -20, 29;
     5, -27, 1, -5, 17, 26, 35, 24, -2, -9, -20, 9, -10, -33, 19, 10, 14, 13, -49, 14, -23;
     8, -27, -2, -8, 20, 29, 29, 24, -5, -9, -14, 9, -7, -33, 25, 7, 8, 10, -46, 17, -26;
     0, -24, 0, 0, 9, 24, 27, 18, -6, 0, -18, 12, -6, -30, 21, 6, 12, 12, -42, 15, -21;
     1, 24, 2, -1, -11, -17, -20, -15, 2, 0, 14, -12, 4, 27, -19, -4, -11, -13, 34, -14, 20;
     8, -3, -2, 1, 2, 5, 11, 6, 1, -9, -5, -3, -10, -3, 4, 10, 5, -2, -13, 2, -5;
     -4, 33, 1, 4, -19, -34, -37, -30, 4, 9, 25, -12, 5, 42, -29, -5, -16, -17, 56, -19, 34;
     -7, 9, 4, 7, -13, -13, -13, -12, 1, 9, 1, 0, 5, 12, -5, -5, -7, -2, 20, -7, 16;
     4, -45, -1, -4, 28, 46, 46, 39, -7, -9, -34, 18, -8, -57, 44, 8, 22, 23, -77, 31, -49;
     5, -42, 1, -5, 26, 41, 44, 33, -8, -9, -29, 21, -7, -54, 40, 7, 17, 25, -73, 29, -44;
     -8, 9, 2, 8, -11, -11, -2, -6, 5, 0, -4, 0, -2, 6, -7, 2, 1, -1, 10, 1, 8]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem nineIncidenceInverse_mul : nineIncidenceInverse * auxiliaryIncidence = (9 : ℤ) • 1 := by
  apply Matrix.ext
  intro i
  fin_cases i <;> decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem mul_nineIncidenceInverse : auxiliaryIncidence * nineIncidenceInverse = (9 : ℤ) • 1 := by
  apply Matrix.ext
  intro i
  fin_cases i <;> decide

theorem nineIncidenceInverse_first : nineIncidenceInverse 0 0 = -4 := rfl

/-- The least positive common multiplier for arbitrary integral evaluation
vectors is nine. The first coordinate of the first inverse column forces it. -/
theorem incidence_denominator_iff (m : ℤ) :
    (∀ e : Fin 21 → ℤ, ∃ a : Fin 21 → ℤ, auxiliaryIncidence *ᵥ a = m • e) ↔ 9 ∣ m := by
  constructor
  · intro h
    let e : Fin 21 → ℤ := Pi.single (0 : Fin 21) 1
    obtain ⟨a,ha⟩ := h e
    have he := congrArg (Matrix.mulVec nineIncidenceInverse) ha
    rw [Matrix.mulVec_mulVec,nineIncidenceInverse_mul,Matrix.smul_mulVec,Matrix.one_mulVec,
      Matrix.mulVec_smul] at he
    have hzero := congrFun he 0
    have hfirst : (nineIncidenceInverse *ᵥ e) 0 = -4 := by decide
    change 9 * a 0 = m * ((nineIncidenceInverse *ᵥ e) 0) at hzero
    rw [hfirst] at hzero
    exact ⟨m+2*a 0,by linarith⟩
  · rintro ⟨k,rfl⟩ e
    refine ⟨k • (nineIncidenceInverse *ᵥ e),?_⟩
    rw [Matrix.mulVec_smul,Matrix.mulVec_mulVec,mul_nineIncidenceInverse,Matrix.smul_mulVec,
      Matrix.one_mulVec,smul_smul,mul_comm k]

private abbrev rationalIncidence := (Int.castRingHom ℚ).mapMatrix auxiliaryIncidence
private abbrev rationalCertificate := (Int.castRingHom ℚ).mapMatrix nineIncidenceInverse

private theorem rational_certificate : rationalCertificate * rationalIncidence = (9 : ℚ) • 1 := by
  ext i j
  have h := congrArg (fun M : Matrix (Fin 21) (Fin 21) ℤ => (M i j : ℚ)) nineIncidenceInverse_mul
  simpa [rationalIncidence,rationalCertificate,Matrix.mul_apply,Matrix.smul_apply,Matrix.one_apply,apply_ite] using h

theorem auxiliaryIncidence_inverse : ((Int.castRingHom ℚ).mapMatrix auxiliaryIncidence)⁻¹ =
    (1/9 : ℚ) • (Int.castRingHom ℚ).mapMatrix nineIncidenceInverse := by
  apply Matrix.inv_eq_left_inv
  rw [Matrix.smul_mul,rational_certificate,smul_smul]
  norm_num

theorem auxiliaryIncidence_inverse_first :
    (((Int.castRingHom ℚ).mapMatrix auxiliaryIncidence)⁻¹) 0 0 = (-4/9 : ℚ) := by
  rw [auxiliaryIncidence_inverse]
  change (1/9 : ℚ) * (nineIncidenceInverse 0 0 : ℚ) = _
  rw [nineIncidenceInverse_first]
  norm_num

/-- Integral auxiliary evaluations give an integral plane combination after
multiplication by nine in the official rationalized homology. -/
theorem nine_rationalized_in_plane_span (x : (standardZ cubic).homology 4)
    (hperiod : integralGriffithsPeriod x = 0)
    (haux : ∀ i, ∃ z : ℤ, auxiliaryEvaluation i (integralToOfficial x) = (z : ℚ)) :
    ∃ a : Fin 21 → ℤ, (9 : ℤ) • integralToOfficial x = integralToOfficial (∑ i, a i • integralYangYuClass i) := by
  have hx : integralToOfficial x ∈ Submodule.span ℚ (Set.range yangYuClass) := by
    rw [← middle_hodge_eq_plane_span,diagonal_eq_single_period_kernel]
    exact hperiod
  obtain ⟨q,hq⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hx
  choose e he using haux
  have hev : rationalIncidence *ᵥ q = fun i => (e i : ℚ) := by
    funext i
    rw [← he i,← hq,map_sum]
    change ∑ j, (auxiliaryIncidence i j : ℚ) * q j = _
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul,auxiliaryEvaluation_yangYu,smul_eq_mul,mul_comm]
  have heq := congrArg (Matrix.mulVec rationalCertificate) hev
  rw [Matrix.mulVec_mulVec,rational_certificate,Matrix.smul_mulVec,Matrix.one_mulVec] at heq
  refine ⟨nineIncidenceInverse *ᵥ e,?_⟩
  rw [← hq,Finset.smul_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hi : (9:ℚ) * q i = ((nineIncidenceInverse *ᵥ e) i : ℚ) := by
    have hi := congrFun heq i
    change (9:ℚ) * q i = ∑ j, (nineIncidenceInverse i j : ℚ)*(e j : ℚ) at hi
    simpa [Matrix.mulVec,dotProduct] using hi
  rw [map_smul,integralToOfficial_yangYu,← Int.cast_smul_eq_zsmul ℚ,smul_smul,
    ← Int.cast_smul_eq_zsmul ℚ]
  simpa using congrArg (fun k : ℚ => k • yangYuClass i) hi

end
end OMA.FermatFourfold.Pham
