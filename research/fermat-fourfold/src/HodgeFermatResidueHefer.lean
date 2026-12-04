import HodgeFermatResidueTube

/-! # The Fermat cubic Hefer form for the projective Koppelman formula

For the untwisted smooth cubic in projective five-space, Andersson,
*Global Koppelman Formulas on (Singular) Projective Varieties*,
Proposition 8.1 and equations (8.2), (8.3), specialize to exponent two.
Equation (8.14) fixes the affine normalization by 2πi. The following
computations concern the polynomial input to that kernel.
-/
namespace OMA.FermatFourfold.Pham.Hefer
noncomputable section

abbrev V := Fin 6 → ℂ

def normalization : ℂ := 2 * (Real.pi : ℂ) * Complex.I

theorem normalization_ne : normalization ≠ 0 := by
  unfold normalization
  exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero

def numerator (w z : V) (i : Fin 6) : ℂ := w i^2 + w i * z i + z i^2

theorem telescoping (w z : V) :
    ∑ i, (w i - z i) * numerator w z i = fermatValue w - fermatValue z := by
  rw [fermatValue,fermatValue,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold numerator
  ring

def oneForm (w z : V) : V →L[ℂ] ℂ :=
  normalization⁻¹ • ∑ i : Fin 6, numerator w z i • ContinuousLinearMap.proj i

theorem oneForm_apply (w z v : V) :
    oneForm w z v = normalization⁻¹ * ∑ i, numerator w z i * v i := by
  simp [oneForm,smul_eq_mul]

theorem oneForm_smooth (r : ℕ) : ContDiff ℂ r (fun a : V × V => oneForm a.1 a.2) := by
  unfold oneForm numerator
  apply ContDiff.const_smul
  apply ContDiff.sum
  intro i _
  fun_prop

/-- Contraction with the normalized displacement gives the defining cubic
difference, including the factor adopted in Andersson (8.14). -/
theorem contract_displacement (w z : V) :
    oneForm w z (normalization • (w-z)) = fermatValue w - fermatValue z := by
  rw [map_smul,oneForm_apply]
  simp only [smul_eq_mul,Pi.sub_apply,← mul_assoc,mul_inv_cancel₀ normalization_ne,one_mul]
  simpa only [mul_comm] using telescoping w z

theorem same_fibre (w z : V) (h : fermatValue w = fermatValue z) :
    oneForm w z (w-z) = 0 := by
  have he := contract_displacement w z
  rw [map_smul,h,sub_self,smul_eq_mul] at he
  exact (mul_eq_zero.mp he).resolve_left normalization_ne

theorem homogeneous (a : ℂ) (w z : V) :
    oneForm (a • w) (a • z) = a^2 • oneForm w z := by
  ext v
  have hn (i : Fin 6) : numerator (a • w) (a • z) i = a^2 * numerator w z i := by
    simp only [numerator,Pi.smul_apply,smul_eq_mul]
    ring
  simp only [_root_.smul_apply,oneForm_apply,hn,smul_eq_mul,mul_assoc,← Finset.mul_sum]
  ring

/-- On the diagonal, twice πi times the affine Hefer form is the actual
complex Fréchet derivative of the homogeneous cubic. -/
theorem diagonal_hasFDerivAt (z : V) :
    HasFDerivAt fermatValue (normalization • oneForm z z) z := by
  have h := HasFDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 6 => ℂ) i).hasFDerivAt (x := z)).pow 3
  apply h.congr_fderiv
  ext v
  simp only [_root_.sum_apply,_root_.smul_apply,ContinuousLinearMap.proj_apply,
    oneForm_apply,numerator,smul_eq_mul,← mul_assoc,mul_inv_cancel₀ normalization_ne,one_mul]
  apply Finset.sum_congr rfl
  intro i _
  push_cast
  ring

theorem diagonal_derivative (z : V) :
    normalization • oneForm z z = fderiv ℂ fermatValue z :=
  (diagonal_hasFDerivAt z).fderiv.symm

/-- The twist bound, weight exponent, and positive antiholomorphic degree
in the hypotheses of Andersson's complete-intersection formula. -/
theorem cubic_kernel_degrees :
    (3 : ℤ) - 5 ≤ 0 ∧ (0 : ℤ) + 5 - 3 = 2 ∧ 0 < (4 : ℕ) := by decide

end
end OMA.FermatFourfold.Pham.Hefer
