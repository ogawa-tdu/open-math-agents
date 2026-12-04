import HodgeFermatResidueMartinelliDerivative

/-! The smooth regularization of the Bochner–Martinelli coefficients in
four complex variables, with the same Wirtinger convention as the
singular kernel. Its divergence formula also holds at the origin. -/
namespace OMA.FermatFourfold.Pham.Martinelli
noncomputable section

def regularizedCoefficient (ε : ℝ) (i : Fin 4) (z : V) : ℂ :=
  star (z i) / ((radiusSq z + ε : ℝ) : ℂ)^4

private theorem regularizedCoefficient_eq (ε : ℝ) (i : Fin 4) :
    regularizedCoefficient ε i = fun z => star (z i) * ((energy z + (ε : ℂ))^4)⁻¹ := by
  funext z
  simp only [regularizedCoefficient, energy_eq, Complex.ofReal_add, div_eq_mul_inv]

private theorem denominator_ne {ε : ℝ} (hε : 0 < ε) (z : V) : energy z + (ε : ℂ) ≠ 0 := by
  rw [energy_eq, ← Complex.ofReal_add]
  exact_mod_cast (add_pos_of_nonneg_of_pos (radiusSq_nonneg z) hε).ne'

private theorem energy_smooth (r : WithTop ℕ∞) : ContDiff ℝ r energy := by
  exact ContDiff.sum fun i _ => (coordinateProjection i).contDiff.mul (conjugateCoordinate i).contDiff

theorem regularizedCoefficient_smooth (ε : ℝ) (hε : 0 < ε) (i : Fin 4) (r : WithTop ℕ∞) :
    ContDiff ℝ r (regularizedCoefficient ε i) := by
  rw [regularizedCoefficient_eq]
  exact (conjugateCoordinate i).contDiff.mul ((((energy_smooth r).add contDiff_const).pow 4).fun_inv
    fun z => pow_ne_zero 4 (denominator_ne hε z))

theorem regularized_deriv_single (ε : ℝ) (hε : 0 < ε) (z : V) (i : Fin 4) (c : ℂ) :
    fderiv ℝ (regularizedCoefficient ε i) z (Pi.single i c) =
      star c / (energy z + ε)^4 -
        4 * star (z i) * (z i * star c + star (z i) * c) / (energy z + ε)^5 := by
  let s := energy z + (ε : ℂ)
  have hs : s ≠ 0 := denominator_ne hε z
  have hE := ((energy_hasFDerivAt z).add_const (ε : ℂ)).pow 4
  have hI := ((hasDerivAt_inv (pow_ne_zero 4 hs)).hasFDerivAt.restrictScalars ℝ).comp z hE
  have h := ((conjugateCoordinate i).hasFDerivAt (x := z)).mul hI
  rw [regularizedCoefficient_eq, show fderiv ℝ (fun x => star (x i) * ((energy x + (ε : ℂ))^4)⁻¹) z = _
    from h.fderiv]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply]
  change star (z i) * ((4 • s^(4-1 : ℕ)) * derivativeEnergy z (Pi.single i c) * _) +
    (s^4)⁻¹ * star ((Pi.single i c : V) i) = star c / s^4 -
    4 * star (z i) * (z i * star c + star (z i) * c) / s^5
  rw [energy_deriv_single, Pi.single_eq_same]
  simp only [nsmul_eq_mul]
  field_simp [hs]
  ring

theorem regularized_wirtinger (ε : ℝ) (hε : 0 < ε) (z : V) (i : Fin 4) :
    wirtinger (regularizedCoefficient ε i) z i = 1 / (energy z + ε)^4 -
      4 * z i * star (z i) / (energy z + ε)^5 := by
  simp only [wirtinger, regularized_deriv_single ε hε z, star_one, Complex.star_def, Complex.conj_I,
    mul_one]
  ring_nf
  simp [Complex.I_sq]
  ring

/-- The regularized divergence is the real radial density, including at z = 0. -/
theorem regularized_sum_wirtinger (ε : ℝ) (hε : 0 < ε) (z : V) :
    ∑ i, wirtinger (regularizedCoefficient ε i) z i =
      ((4 * ε / (radiusSq z + ε)^5 : ℝ) : ℂ) := by
  have h0 := denominator_ne hε z
  simp only [regularized_wirtinger ε hε z, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, ← Finset.sum_div]
  rw [show (∑ i, 4 * z i * star (z i)) = 4 * energy z by
    simp only [energy, Finset.mul_sum, mul_assoc]]
  push_cast
  rw [← energy_eq]
  field_simp [h0]
  ring

end
end OMA.FermatFourfold.Pham.Martinelli
