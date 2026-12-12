import HodgeFermatKoppelmanCofactor
import HodgeFermatKoppelmanMetric

/-! Polarization of the tangent Gram frame and the Jacobian in the
normal-first cofactor of the projective kernel. -/
namespace OMA.FermatFourfold.Pham.KoppelmanLeray
open ResidueCharts KoppelmanOff KoppelmanGram Martinelli
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

private def prodSum {n : ℕ} (a b : Fin n → ℂ) := ∑ i, a i * b i

private theorem prodSum_add_left {n : ℕ} (a b c : Fin n → ℂ) :
    prodSum (a+b) c = prodSum a c + prodSum b c := by
  simp only [prodSum, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private theorem prodSum_add_right {n : ℕ} (a b c : Fin n → ℂ) :
    prodSum a (b+c) = prodSum a b + prodSum a c := by
  simp only [prodSum, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private theorem prodSum_smul_left {n : ℕ} (a b : Fin n → ℂ) (c : ℂ) :
    prodSum (c • a) b = c * prodSum a b := by
  simp only [prodSum, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

private theorem prodSum_smul_right {n : ℕ} (a b : Fin n → ℂ) (c : ℂ) :
    prodSum a (c • b) = c * prodSum a b := by
  simp only [prodSum, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm]

theorem polarizedGram_tangentFrame (A : ProjectiveChart) {x : V} (hx : x ∈ A.target) (u v : V) :
    polarizedGram (A.lift x) (fderiv ℂ A.lift x v) (star (fderiv ℂ A.lift x u)) =
      ∑ i, star (tangentFrame A hx u i) * tangentFrame A hx v i := by
  let S := fderiv ℂ A.lift x
  let L := tangentFrame A hx
  let w := A.lift x
  let B (a b : V) := polarizedGram w (S b) (star (S a)) - prodSum (star (L a)) (L b)
  have hd (a : V) : B a a = 0 := by
    dsimp only [B, w, S]
    rw [polarizedGram_star, ← tangentFrame_metric A hx, sub_eq_zero]
    simp only [radiusSq, Complex.ofReal_sum, prodSum, Pi.star_apply, Complex.star_def,
      ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, L]
  have he (c : ℂ) : B (u + c • v) (u + c • v) =
      B u u + c * B u v + star c * B v u + star c * c * B v v := by
    simp only [B, polarizedGram_eq, show dot = (prodSum (n := 6)) from rfl,
      map_add, map_smul, star_add, star_smul, prodSum_add_left, prodSum_add_right,
      prodSum_smul_left, prodSum_smul_right]
    ring
  have ha := he 1
  have hb := he Complex.I
  simp only [hd, star_one, one_mul, mul_zero, zero_add, add_zero] at ha
  simp only [hd, zero_add, Complex.star_def, Complex.conj_I, mul_zero, add_zero, neg_mul] at hb
  have hh : Complex.I * (B u v - B v u) = 0 := by linear_combination -hb
  have hdiff := (mul_eq_zero.mp hh).resolve_left Complex.I_ne_zero
  have hz : B u v = 0 := by linear_combination (hdiff - ha) / 2
  exact sub_eq_zero.mp hz

/-- The determinant of four evaluated frozen covectors contains exactly
the positive real Jacobian of the complex tangent frame. -/
theorem frozen_determinant_jacobian (A : ProjectiveChart) {x : V} (hx : x ∈ A.target)
    (u : Fin 4 → V) :
    residueFactor A x * determinant (Fin.cons
      (affineRow A.pivot (Hefer.Projective.weightedHefer (A.lift x) (A.lift x)))
      (fun i => affineNumerator A.pivot (A.lift x) (star (fderiv ℂ A.lift x (u i))))) =
      (frameJacobian (tangentFrame A hx) : ℂ) * star (Matrix.of u).det := by
  let L := tangentFrame A hx
  let D := LinearMap.toMatrix' L.toLinearEquiv.toLinearMap
  let U := Matrix.of u
  let C := (starRingEnd ℂ).mapMatrix U
  have hrow (i j : Fin 4) : (C * D.conjTranspose) i j = star (L (u i) j) := by
    have hs : (D.mulVec (u i)) j = L (u i) j := congrFun
      (LinearMap.toMatrix'_mulVec L.toLinearEquiv.toLinearMap (u i)) j
    rw [← hs]
    change (∑ k, star (u i k) * star (D j k)) = star (∑ k, D j k * u i k)
    rw [star_sum]
    simp only [star_mul]
  rw [residueFactor_frozen_determinant A hx]
  have hM : (Matrix.of (fun i j => polarizedGram (A.lift x) (fderiv ℂ A.lift x (Pi.single j 1))
      (star (fderiv ℂ A.lift x (u i))))) = C * D.conjTranspose * D := by
    ext i j
    rw [Matrix.of_apply, polarizedGram_tangentFrame A hx, Matrix.mul_apply]
    simp only [hrow]
    rfl
  rw [hM, Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose]
  have hC : C.det = star U.det := ((starRingEnd ℂ).map_det U).symm
  have hJ : star D.det * D.det = (frameJacobian L : ℂ) := by
    dsimp only [D]
    rw [LinearMap.det_toMatrix', Complex.star_def, ← Complex.normSq_eq_conj_mul_self]
    simp only [frameJacobian, ContinuousLinearMap.det, Complex.normSq_eq_norm_sq]
    rfl
  rw [hC, mul_assoc, hJ, mul_comm]

end
end OMA.FermatFourfold.Pham.KoppelmanLeray
