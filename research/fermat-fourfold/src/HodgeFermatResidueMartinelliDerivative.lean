import HodgeFermatResidueMartinelli

/-! # The off-diagonal Bochner–Martinelli differential identity

Each Wirtinger derivative is assembled from the true real Fréchet
derivative along the two real coordinate axes in its complex line.
-/
namespace OMA.FermatFourfold.Pham.Martinelli
open Filter
open scoped Topology
noncomputable section

def energy (z : V) : ℂ := ∑ i, z i * star (z i)

theorem energy_eq (z : V) : energy z = (radiusSq z : ℂ) := by
  unfold energy radiusSq
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  rw [← Complex.ofReal_pow,Complex.sq_norm,Complex.normSq_eq_conj_mul_self]
  exact mul_comm _ _

def coordinateProjection (i : Fin 4) : V →L[ℝ] ℂ := ContinuousLinearMap.proj i
def conjugateCoordinate (i : Fin 4) : V →L[ℝ] ℂ :=
  Complex.conjCLE.toContinuousLinearMap.comp (coordinateProjection i)

def derivativeEnergy (z : V) : V →L[ℝ] ℂ :=
  ∑ i, (z i • conjugateCoordinate i + star (z i) • coordinateProjection i)

theorem energy_hasFDerivAt (z : V) : HasFDerivAt energy (derivativeEnergy z) z :=
  HasFDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    ((coordinateProjection i).hasFDerivAt (x := z)).mul ((conjugateCoordinate i).hasFDerivAt (x := z))

theorem energy_deriv_single (z : V) (i : Fin 4) (c : ℂ) :
    derivativeEnergy z (Pi.single i c) = z i * star c + star (z i) * c := by
  simp only [derivativeEnergy,_root_.sum_apply,_root_.add_apply,_root_.smul_apply,smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · simp [coordinateProjection, conjugateCoordinate]
  · intro j _ hj
    simp [coordinateProjection, conjugateCoordinate, Pi.single_eq_of_ne hj]
  · simp

private theorem coeff_eq (i : Fin 4) :
    coefficient i = fun z => conjugateCoordinate i z * (energy z^4)⁻¹ := by
  funext z
  rw [coefficient,div_eq_mul_inv,energy_eq]
  rfl

theorem coeff_deriv_single (z : V) (hz : z ≠ 0) (i : Fin 4) (c : ℂ) :
    fderiv ℝ (coefficient i) z (Pi.single i c) =
      star c / energy z^4 - 4 * star (z i) * (z i * star c + star (z i) * c) / energy z^5 := by
  have h0 : energy z ≠ 0 := by rw [energy_eq]; exact_mod_cast (radiusSq_pos hz).ne'
  have hE := (energy_hasFDerivAt z).pow 4
  have hI := ((hasDerivAt_inv (pow_ne_zero 4 h0)).hasFDerivAt.restrictScalars ℝ).comp z hE
  have h := ((conjugateCoordinate i).hasFDerivAt (x := z)).mul hI
  rw [coeff_eq, show fderiv ℝ (fun x => conjugateCoordinate i x * (energy x ^ 4)⁻¹) z = _ from h.fderiv]
  simp only [_root_.add_apply,_root_.smul_apply,smul_eq_mul,ContinuousLinearMap.comp_apply]
  change star (z i) * ((4 • energy z^(4-1 : ℕ)) * derivativeEnergy z (Pi.single i c) * _) +
    (energy z^4)⁻¹ * star ((Pi.single i c : V) i) = _
  rw [energy_deriv_single,Pi.single_eq_same]
  simp only [nsmul_eq_mul]
  field_simp [h0]
  ring

def wirtinger (f : V → ℂ) (z : V) (i : Fin 4) : ℂ :=
  (fderiv ℝ f z (Pi.single i 1) + Complex.I * fderiv ℝ f z (Pi.single i Complex.I)) / 2

theorem wirtinger_coefficient (z : V) (hz : z ≠ 0) (i : Fin 4) :
    wirtinger (coefficient i) z i = 1 / energy z^4 - 4 * z i * star (z i) / energy z^5 := by
  simp only [wirtinger,coeff_deriv_single z hz,star_one,Complex.star_def,Complex.conj_I,
    mul_one]
  ring_nf
  simp [Complex.I_sq]
  ring

/-- Vanishing of the `dbar` divergence away from the diagonal singularity. -/
theorem sum_wirtinger_eq_zero (z : V) (hz : z ≠ 0) :
    ∑ i, wirtinger (coefficient i) z i = 0 := by
  have h0 : energy z ≠ 0 := by rw [energy_eq]; exact_mod_cast (radiusSq_pos hz).ne'
  simp only [wirtinger_coefficient z hz,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,← Finset.sum_div]
  rw [show (∑ i, 4 * z i * star (z i)) = 4 * energy z by
    simp only [energy,Finset.mul_sum,mul_assoc]]
  field_simp [h0]
  ring

end
end OMA.FermatFourfold.Pham.Martinelli
