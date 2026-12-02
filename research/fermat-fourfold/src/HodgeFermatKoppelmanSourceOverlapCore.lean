import HodgeFermatKoppelmanSingularity
import HodgeFermatResidueAdjunctionFrame

/-! Homogeneous six-row expression for the five affine source slots of the
projective kernel. Dropping the pivot records the orientation of that minor. -/
namespace OMA.FermatFourfold.Pham.KoppelmanOff
open Hefer.Projective
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 900000

private def coeffRow (f : Homogeneous →L[ℂ] ℂ) (j : Fin 6) : ℂ := f (Pi.single j 1)

private theorem coeffRow_dot (f : Homogeneous →L[ℂ] ℂ) (w : Homogeneous) :
    dot (coeffRow f) w = f w := by
  have he : (∑ i, w i • (Pi.single i 1 : Homogeneous)) = w := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  calc
    _ = f (∑ i, w i • (Pi.single i 1 : Homogeneous)) := by simp [coeffRow, dot, mul_comm]
    _ = _ := congrArg f he

private def horizontalRows (w z t : Homogeneous) (u : Fin 3 → Homogeneous) : Fin 5 → Homogeneous :=
  Fin.cons (coeffRow (weightedHefer w z)) (Fin.cons (lerayNumerator w t)
    (fun j => lerayNumerator w (u j)))

private theorem rows_annihilate {w : Homogeneous} (hw : w ≠ 0) (z t : Homogeneous)
    (u : Fin 3 → Homogeneous) (i : Fin 5) : dot (horizontalRows w z t u i) w = 0 := by
  have h (v : Homogeneous) : dot (lerayNumerator w v) w = 0 := by
    change polarizedGram w w v = _
    rw [polarizedGram_eq, mul_comm, sub_self]
  induction i using Fin.cases with
  | zero => exact (coeffRow_dot _ _).trans (weightedHefer_horizontal w z hw)
  | succ j => induction j using Fin.cases with
    | zero => exact h t
    | succ j => exact h (u j)

private theorem det_first_congr {w a b : Homogeneous} (hw : w ≠ 0)
    (h : dot a w = dot b w) (R : Fin 5 → Homogeneous) (hr : ∀ j, dot (R j) w = 0) :
    (Matrix.of (Fin.cons a R)).det = (Matrix.of (Fin.cons b R)).det := by
  let M : Matrix (Fin 6) (Fin 6) ℂ := Fin.cons (a-b) R
  have hM : M.mulVec w = 0 := by
    funext i
    induction i using Fin.cases with
    | zero =>
      change (∑ j, (a j-b j)*w j) = 0
      simpa [dot,sub_mul,Finset.sum_sub_distrib] using sub_eq_zero.mpr h
    | succ j => exact hr j
  have hz : M.det = 0 := by
    by_contra hn
    exact hw (M.mulVec_injective_of_det_ne_zero hn (hM.trans M.mulVec_zero.symm))
  apply sub_eq_zero.mp
  rw [← hz, Matrix.det_succ_row_zero, Matrix.det_succ_row_zero, Matrix.det_succ_row_zero,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  let m := ((Matrix.of R).submatrix id j.succAbove).det
  change (-1:ℂ)^j.val * a j * m - (-1:ℂ)^j.val * b j * m = (-1:ℂ)^j.val * (a j - b j) * m
  ring

private theorem minor_pivot (w z t : Homogeneous) (u : Fin 3 → Homogeneous)
    (k : Fin 6) (hk : w k = 1) :
    (Matrix.of (Fin.cons (coeffRow (alpha w)) (horizontalRows w z t u))).det =
      (-1:ℂ)^k.val * ((Matrix.of (horizontalRows w z t u)).submatrix id k.succAbove).det := by
  have hw : w ≠ 0 := by intro e; simp [e] at hk
  let R := horizontalRows w z t u
  let M : Matrix (Fin 6) (Fin 6) ℂ := Fin.cons (Pi.single k 1) R
  have hfirst : dot (coeffRow (alpha w)) w = dot (Pi.single k 1) w := by
    rw [coeffRow_dot, alpha_self hw]
    simp [dot, Pi.single_apply, ite_mul, hk]
  rw [det_first_congr hw hfirst _ (rows_annihilate hw _ _ _)]
  change M.det = _
  rw [Matrix.det_succ_row_zero, Finset.sum_eq_single k]
  · change _ * (Pi.single k 1 : Homogeneous) k * _ = _
    rw [Pi.single_eq_same,mul_one]
    rfl
  · intro j _ hj
    change _ * (Pi.single k 1 : Homogeneous) j * _ = _
    simp [Pi.single_eq_of_ne hj]
  · simp

/-- The first row completes the horizontal rows by a covector with value one
on the source radial vector. Its affine minor accounts for the pivot orientation. -/
def sourceCore (w z t : Homogeneous) (u : Fin 3 → Homogeneous) : ℂ :=
  (Matrix.of (Fin.cons (coeffRow (alpha w)) (horizontalRows w z t u))).det / (polarizedGram w z t)^4

theorem sourceCore_pivot (k : Fin 6) (w z t : Homogeneous) (u : Fin 3 → Homogeneous)
    (hk : w k = 1) : sourceCore w z t u = (-1:ℂ)^k.val * polarizedKernel k w z t u := by
  by_cases h : polarizedGram w z t = 0
  · have hb : lerayRow k w z t = 0 := by ext j; simp [lerayRow,h]
    change _ = _ * ((numerator _ (lerayRow k w z t)) _)
    simp [sourceCore,h,hb]
  rw [polarizedKernel_cancel _ _ _ _ h,sourceCore,minor_pivot _ _ _ _ _ hk, mul_div_assoc]
  congr 2
  apply congrArg Matrix.det
  ext i j
  induction i using Fin.cases with
  | zero => rfl
  | succ i => induction i using Fin.cases <;> exact (affineNumerator_apply _ _ _ _).symm

private theorem alpha_scale {c : ℂ} (hc : c ≠ 0) (w v : Homogeneous) :
    alpha (c • w) v = c⁻¹ * alpha w v := by
  rw [alpha_apply, alpha_apply]
  simp only [Pi.smul_apply,smul_eq_mul,star_mul]
  have h₁ : (∑ i, v i * (star (w i) * star c)) = star c * ∑ i, v i * star (w i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h₂ : (∑ i, c * w i * (star (w i) * star c)) =
      (c * star c) * ∑ i, w i * star (w i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h₁,h₂]
  simp [div_eq_mul_inv, mul_inv_rev, hc, mul_comm, mul_left_comm, mul_assoc]

private theorem hefer_source_scale {c : ℂ} (hc : c ≠ 0) (w z v : Homogeneous) :
    weightedHefer (c • w) z v = (c⁻¹)^2 * weightedHefer w z v := by
  have hα (a : Homogeneous) : alpha (c • w) a • (c • w) = alpha w a • w := by
    rw [alpha_scale hc,smul_smul]
    congr 1
    field_simp
  have hh : horizontal (c • w) v = horizontal w v := by simp only [horizontal_apply, hα]
  unfold weightedHefer heferOne
  simp only [_root_.smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply]
  rw [hα,hh,alpha_scale hc,mul_pow,mul_assoc]

private theorem lerayNumerator_source_scale (c : ℂ) (w v : Homogeneous) (j : Fin 6) :
    lerayNumerator (c • w) v j = (c * star c) * lerayNumerator w v j := by
  have h (a : Homogeneous) : dot a (c • w) = c * dot a w := by
    simp [dot, Finset.mul_sum, mul_left_comm]
  have h' : dot (star (c • w)) w = star c * dot (star w) w := by
    simp [dot, Finset.mul_sum, mul_assoc]
  simp only [lerayNumerator,h,h',Pi.smul_apply,smul_eq_mul,star_mul]
  ring

theorem sourceCore_scale {c : ℂ} (hc : c ≠ 0) (w z t : Homogeneous) (u : Fin 3 → Homogeneous) :
    sourceCore (c • w) z t u = (c⁻¹)^3 * sourceCore w z t u := by
  let scales : Fin 6 → ℂ := Fin.cons c⁻¹ (Fin.cons ((c⁻¹)^2) (fun _ : Fin 4 => c * star c))
  let M : Matrix (Fin 6) (Fin 6) ℂ := Fin.cons (coeffRow (alpha w)) (horizontalRows w z t u)
  have he : Matrix.of (Fin.cons (coeffRow (alpha (c • w))) (horizontalRows (c • w) z t u)) =
      (fun i j => scales i * M i j : Matrix (Fin 6) (Fin 6) ℂ) := by
    ext i j
    induction i using Fin.cases with
    | zero => exact alpha_scale hc _ _
    | succ i =>
      induction i using Fin.cases with
      | zero => exact hefer_source_scale hc _ _ _
      | succ i => induction i using Fin.cases <;> exact lerayNumerator_source_scale _ _ _ _
  have hg : polarizedGram (c • w) z t = (c * star c) * polarizedGram w z t := by
    simp only [polarizedGram,dot,lerayNumerator_source_scale,Finset.mul_sum,mul_assoc]
  have hprod : (∏ i, scales i) = (c⁻¹)^3 * (c * star c)^4 := by
    simp [scales,Fin.prod_univ_succ]
    ring
  have hc' : star c ≠ 0 := by simpa using hc
  unfold sourceCore
  rw [he, show Matrix.det (fun i j => scales i * M i j) = _ from
    Matrix.det_mul_column scales M, hprod, hg, mul_pow]
  change _ = _ * (M.det / _)
  field_simp

end
end OMA.FermatFourfold.Pham.KoppelmanOff
