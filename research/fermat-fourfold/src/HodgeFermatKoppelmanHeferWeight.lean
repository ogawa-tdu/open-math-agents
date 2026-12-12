import HodgeFermatKoppelmanHefer

/-! The curvature component of Andersson's positive projective weight.
Mixed forms are evaluated with the antiholomorphic direction first and the
holomorphic direction second; this order fixes the contraction sign. -/
namespace OMA.FermatFourfold.Pham.Hefer.Projective
noncomputable section

def dbar (f : V → ℂ) (ζ u : V) : ℂ :=
  (fderiv ℝ f ζ u + Complex.I * fderiv ℝ f ζ (Complex.I • u)) / 2

private def pr (i : Fin 6) : V →L[ℝ] ℂ := ContinuousLinearMap.proj i
private def conjPr (i : Fin 6) : V →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap.comp (pr i)
private def antiholPair (v : V) : V →L[ℝ] ℂ := ∑ i, v i • conjPr i
private def holPair (v : V) : V →L[ℝ] ℂ := ∑ i, star (v i) • pr i
private def energy (ζ : V) : ℂ := ∑ i, ζ i * star (ζ i)

private theorem antiholPair_apply (v u : V) : antiholPair v u = ∑ i, v i * star (u i) := by
  simp [antiholPair, conjPr, pr]

private theorem holPair_apply (v u : V) : holPair v u = ∑ i, star (v i) * u i := by
  simp [holPair, pr]

private theorem energy_hasFDerivAt (ζ : V) : HasFDerivAt energy (antiholPair ζ + holPair ζ) ζ := by
  rw [antiholPair, holPair, ← Finset.sum_add_distrib]
  exact HasFDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    ((pr i).hasFDerivAt (x := ζ)).mul ((conjPr i).hasFDerivAt (x := ζ))

private theorem alpha_hasFDerivAt {ζ : V} (hζ : ζ ≠ 0) (v : V) :
    HasFDerivAt (fun w => alpha w v)
      ((energy ζ)⁻¹ • antiholPair v -
        (antiholPair v ζ / (energy ζ)^2) • (antiholPair ζ + holPair ζ)) ζ := by
  have h0 : energy ζ ≠ 0 := OMA.HolomorphicSurface.projPt_den_ne_zero hζ
  have hI := ((hasDerivAt_inv h0).hasFDerivAt.restrictScalars ℝ).comp ζ (energy_hasFDerivAt ζ)
  have he : (fun w => alpha w v) = fun w => antiholPair v w * (energy w)⁻¹ := by
    funext w
    rw [alpha_apply, antiholPair_apply, div_eq_mul_inv, energy]
  rw [he]
  apply (((antiholPair v).hasFDerivAt).mul hI).congr_fderiv
  ext u
  simp only [_root_.add_apply, _root_.sub_apply, _root_.smul_apply, smul_eq_mul,
    ContinuousLinearMap.comp_apply]
  change antiholPair v ζ * ((antiholPair ζ u + holPair ζ u) * _) +
    (energy ζ)⁻¹ * antiholPair v u = _
  field_simp [h0]
  ring

private theorem antiholPair_I (v u : V) : antiholPair v (Complex.I • u) =
    -Complex.I * antiholPair v u := by
  simp only [antiholPair_apply, Pi.smul_apply, smul_eq_mul, star_mul, Complex.star_def,
    Complex.conj_I, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem holPair_I (v u : V) : holPair v (Complex.I • u) =
    Complex.I * holPair v u := by
  simp only [holPair_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- The differential of the scalar weight in an antiholomorphic source
direction is the normalized Hermitian pairing with the horizontal projection. -/
theorem dbar_alpha {ζ : V} (hζ : ζ ≠ 0) (u v : V) :
    dbar (fun w => alpha w v) ζ u =
      (∑ i, (horizontal ζ v i) * star (u i)) / (∑ i, ζ i * star (ζ i)) := by
  have h0 : energy ζ ≠ 0 := OMA.HolomorphicSurface.projPt_den_ne_zero hζ
  have hnum : (∑ i, (horizontal ζ v i) * star (u i)) =
      antiholPair v u - alpha ζ v * antiholPair ζ u := by
    simp only [horizontal_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul,
      Finset.sum_sub_distrib, antiholPair_apply, Finset.mul_sum, mul_assoc]
  rw [hnum]
  have ha : alpha ζ v = antiholPair v ζ / energy ζ := by rw [alpha_apply, antiholPair_apply, energy]
  simp only [dbar, (alpha_hasFDerivAt hζ v).fderiv, _root_.sub_apply, _root_.smul_apply,
    _root_.add_apply, smul_eq_mul, antiholPair_I, holPair_I, ha]
  change _ = _ / energy ζ
  field_simp [h0]
  ring_nf
  simp [Complex.I_sq]
  ring

/-- The (1,1) component of α in source directions ordered (anti, hol). -/
def alphaMixed (ζ u v : V) : ℂ :=
  -((∑ i, horizontal ζ v i * star (u i)) / (∑ i, ζ i * star (ζ i))) / normalization

theorem alphaMixed_eq_dbar {ζ : V} (hζ : ζ ≠ 0) (u v : V) :
    alphaMixed ζ u v = -dbar (fun w => alpha w v) ζ u / normalization := by
  rw [dbar_alpha hζ]; rfl

/-- Inserting the holomorphic vector 2πi z into the first slot changes the
displayed (anti, hol) order. This is δ_η α₁ = ∂̄α₀ in (2.4). -/
theorem alpha_weight_contraction {ζ : V} (hζ : ζ ≠ 0) (u z : V) :
    -alphaMixed ζ u (normalization • z) = dbar (fun w => alpha w z) ζ u := by
  rw [dbar_alpha hζ]
  simp only [alphaMixed, map_smul, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  field_simp [normalization_ne, OMA.HolomorphicSurface.projPt_den_ne_zero hζ]

/-- Equation (7.3) in degree (1,1), evaluated on a constant holomorphic
and a constant antiholomorphic direction in the integration variable. -/
theorem dbar_gamma {ζ : V} (hζ : ζ ≠ 0) (u v : V) (j : Fin 6) :
    dbar (fun w => horizontal w v j) ζ u = normalization * ζ j * alphaMixed ζ u v := by
  have he : (fun w => horizontal w v j) = fun w : V => v j - alpha w v * w j := by
    funext w; rfl
  let D := fderiv ℝ (fun w => alpha w v) ζ
  have hD : HasFDerivAt (fun w => alpha w v) D ζ := (alpha_hasFDerivAt hζ v).differentiableAt.hasFDerivAt
  have hf := (hasFDerivAt_const (v j) ζ).sub (hD.mul (pr j).hasFDerivAt)
  rw [alphaMixed_eq_dbar hζ, he]
  have hdf : fderiv ℝ (fun w : V => v j - alpha w v * w j) ζ = _ := hf.fderiv
  simp only [dbar, hdf, zero_sub, pr, ContinuousLinearMap.proj_apply]
  change (-(alpha ζ v * u j + ζ j * D u) +
    Complex.I * (-(alpha ζ v * (Complex.I * u j) + ζ j * D (Complex.I • u)))) / 2 =
      normalization * ζ j * (-((D u + Complex.I * D (Complex.I • u)) / 2) / normalization)
  field_simp [normalization_ne]
  ring_nf
  simp [Complex.I_sq]

/-- Both bidegrees of ∇_η γⱼ = 2πi (zⱼ − αζⱼ), keeping the positive weight
in the untwisted complete-intersection formula. -/
theorem gamma_koszul_components {ζ : V} (hζ : ζ ≠ 0) (z u v : V) (j : Fin 6) :
    horizontal ζ (normalization • z) j = normalization * (z j - alpha ζ z * ζ j) ∧
    -dbar (fun w => horizontal w v j) ζ u = -normalization * ζ j * alphaMixed ζ u v := by
  constructor
  · rw [map_smul]
    rfl
  · rw [dbar_gamma hζ]
    ring

end
end OMA.FermatFourfold.Pham.Hefer.Projective
