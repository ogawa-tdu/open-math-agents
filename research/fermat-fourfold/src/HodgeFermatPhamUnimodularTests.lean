import HodgeFermatIntegralNinePlaneBound
import HodgeFermatPhamIntersectionSigns

/-! Two numerical Pham intersection rows complete nineteen geometric plane
tests to a unimodular matrix. The homology consequence explicitly assumes
integer-valued geometric realizations of the two numerical rows. -/
namespace OMA.FermatFourfold.Pham
open OMA.HodgeFourCycles OMA.IntegralSingular Matrix
noncomputable section

def mixedPhamIncidence : Matrix (Fin 21) (Fin 21) ℤ := fun i j =>
  if i = 0 then dsBaseRow j else if i = 1 then dsRotatedRow j else auxiliaryIncidence i j

private abbrev productMatrix : Matrix (Fin 21) (Fin 21) ℤ :=
  mixedPhamIncidence * nineIncidenceInverse

private abbrev triangularMatrix :=
  productMatrix.updateRow 1 (productMatrix 1 + (5 : ℤ) • productMatrix 0)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem product_corner :
    productMatrix 0 0 = -1 ∧ productMatrix 0 1 = -3 ∧
    productMatrix 1 0 = 5 ∧ productMatrix 1 1 = 12 := by decide

private theorem triangular_tail (i j : Fin 21) (h₀ : i ≠ 0) (h₁ : i ≠ 1) :
    triangularMatrix i j = if i = j then 9 else 0 := by
  rw [triangularMatrix, Matrix.updateRow_ne h₁]
  have h := congrArg (fun M : Matrix (Fin 21) (Fin 21) ℤ => M i j) mul_nineIncidenceInverse
  simpa [productMatrix, Matrix.mul_apply, mixedPhamIncidence, h₀, h₁,
    Matrix.one_apply, Matrix.smul_apply, apply_ite] using h

private theorem triangular_det : triangularMatrix.det = 3 * 9 ^ 19 := by
  obtain ⟨h₀₀, h₀₁, h₁₀, h₁₁⟩ := product_corner
  have htri : triangularMatrix.IsUpperTriangular := by
    intro i j hij
    change j < i at hij
    by_cases h₀ : i = 0
    · omega
    by_cases h₁ : i = 1
    · have hj : j = 0 := by omega
      subst i
      subst j
      rw [triangularMatrix, Matrix.updateRow_self]
      change productMatrix 1 0 + 5 * productMatrix 0 0 = 0
      rw [h₁₀, h₀₀]
      decide
    · rw [triangular_tail i j h₀ h₁, if_neg (ne_of_gt hij)]
  rw [Matrix.det_of_isUpperTriangular htri]
  calc
    _ = ∏ i : Fin 21, (if i = 0 then (-1 : ℤ) else if i = 1 then -3 else 9) := by
      apply Finset.prod_congr rfl
      intro i _
      by_cases h₀ : i = 0
      · subst i
        simpa [triangularMatrix] using h₀₀
      by_cases h₁ : i = 1
      · subst i
        rw [triangularMatrix, Matrix.updateRow_self]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h₁₁, h₀₁, if_neg h₀]
        decide
      · rw [triangular_tail i i h₀ h₁, if_pos rfl, if_neg h₀, if_neg h₁]
    _ = _ := by decide

/-- The base Pham row, its fifth-coordinate rotation and the last nineteen
auxiliary plane rows have determinant minus one over the integers. -/
theorem mixedPhamIncidence_det : Matrix.det mixedPhamIncidence = -1 := by
  have ht := Matrix.det_updateRow_add_smul_self productMatrix (i := 1) (j := 0)
    (by decide) (5 : ℤ)
  change triangularMatrix.det = productMatrix.det at ht
  rw [triangular_det, productMatrix, Matrix.det_mul] at ht
  have hb := Matrix.det_mul auxiliaryIncidence nineIncidenceInverse
  rw [mul_nineIncidenceInverse, Matrix.det_smul, Matrix.det_one, Fintype.card_fin,
    auxiliaryIncidence_det] at hb
  norm_num at ht hb
  have hdet : nineIncidenceInverse.det = -(3 ^ 39) := by linarith only [hb]
  rw [hdet] at ht
  linarith only [ht]

private abbrev rationalMixed := (Int.castRingHom ℚ).mapMatrix mixedPhamIncidence
private abbrev integerInverse : Matrix (Fin 21) (Fin 21) ℤ := (mixedPhamIncidence : Matrix _ _ ℤ)⁻¹
private abbrev rationalInverse := (Int.castRingHom ℚ).mapMatrix integerInverse

private theorem rationalInverse_mul : rationalInverse * rationalMixed = 1 := by
  have hinv : integerInverse * mixedPhamIncidence = 1 := Matrix.nonsing_inv_mul _
    (by rw [mixedPhamIncidence_det]; exact isUnit_one.neg)
  ext i j
  have h := congrArg (fun M : Matrix (Fin 21) (Fin 21) ℤ => (M i j : ℚ)) hinv
  simpa [rationalInverse, rationalMixed, Matrix.mul_apply, Matrix.one_apply, apply_ite] using h

/-- Conditional on rational linear tests realizing the two Pham rows and
taking integer values on integral classes, every integral class of zero
period has integral plane coordinates after rationalization. -/
theorem rationalized_planes_of_two_integral_pham_tests
    (s t : FourHomology cubic →ₗ[ℚ] ℚ)
    (hs : ∀ i, s (yangYuClass i) = (dsBaseRow i : ℚ))
    (ht : ∀ i, t (yangYuClass i) = (dsRotatedRow i : ℚ))
    (hsZ : ∀ x : (standardZ cubic).homology 4, ∃ z : ℤ, s (integralToOfficial x) = (z : ℚ))
    (htZ : ∀ x : (standardZ cubic).homology 4, ∃ z : ℤ, t (integralToOfficial x) = (z : ℚ))
    (x : (standardZ cubic).homology 4) (hperiod : integralGriffithsPeriod x = 0) :
    ∃ a : Fin 21 → ℤ, integralToOfficial x = integralToOfficial (∑ i, a i • integralYangYuClass i) := by
  let test (i : Fin 21) := if i = 0 then s else if i = 1 then t else auxiliaryEvaluation i
  have hrow (i j : Fin 21) : test i (yangYuClass j) = (mixedPhamIncidence i j : ℚ) := by
    by_cases h₀ : i = 0
    · simp [test, mixedPhamIncidence, h₀, hs]
    by_cases h₁ : i = 1
    · simp [test, mixedPhamIncidence, h₁, ht]
    · simp [test, mixedPhamIncidence, h₀, h₁, auxiliaryEvaluation_yangYu]
  have hZ (i : Fin 21) : ∃ z : ℤ, test i (integralToOfficial x) = (z : ℚ) := by
    by_cases h₀ : i = 0
    · simpa [test, h₀] using hsZ x
    by_cases h₁ : i = 1
    · simpa [test, h₀, h₁] using htZ x
    · simpa [test, h₀, h₁] using auxiliaryEvaluation_integral i x
  choose e he using hZ
  have hx : integralToOfficial x ∈ Submodule.span ℚ (Set.range yangYuClass) := by
    rw [← middle_hodge_eq_plane_span, diagonal_eq_single_period_kernel]
    exact hperiod
  obtain ⟨q, hq⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hx
  have hev : rationalMixed *ᵥ q = fun i => (e i : ℚ) := by
    funext i
    rw [← he i, ← hq, map_sum]
    change ∑ j, (mixedPhamIncidence i j : ℚ) * q j = _
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul, hrow, smul_eq_mul, mul_comm]
  have heq := congrArg (Matrix.mulVec rationalInverse) hev
  rw [Matrix.mulVec_mulVec, rationalInverse_mul, Matrix.one_mulVec] at heq
  refine ⟨integerInverse *ᵥ e, ?_⟩
  rw [← hq, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hi : q i = ((integerInverse *ᵥ e) i : ℚ) := by
    have hh := congrFun heq i
    change q i = ∑ j, (integerInverse i j : ℚ) * (e j : ℚ) at hh
    simpa [Matrix.mulVec, dotProduct] using hh
  rw [map_smul, integralToOfficial_yangYu, ← Int.cast_smul_eq_zsmul ℚ, hi]

end
end OMA.FermatFourfold.Pham
