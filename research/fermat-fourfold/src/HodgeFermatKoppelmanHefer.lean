import HodgeFermatResidueHefer

/-! Positive projective Hefer data for the untwisted smooth Fermat cubic.
The component with no antiholomorphic integration-variable differentials
uses the scalar part of Andersson's weight and the one-forms of (7.2).
These are the components of (8.3) that survive a source test of type (0,4). -/
namespace OMA.FermatFourfold.Pham.Hefer.Projective
noncomputable section

/-- The scalar part of the weight, complex-linear in the evaluation point. -/
def alpha (ζ : V) : V →L[ℂ] ℂ :=
  (∑ i, ζ i * star (ζ i))⁻¹ •
    ∑ i : Fin 6, star (ζ i) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 6 => ℂ) i

theorem alpha_apply (ζ v : V) :
    alpha ζ v = (∑ i, v i * star (ζ i)) / (∑ i, ζ i * star (ζ i)) := by
  simp only [alpha, _root_.smul_apply, _root_.sum_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul, div_eq_inv_mul]
  simp_rw [mul_comm (star _) _]

theorem alpha_self {ζ : V} (hζ : ζ ≠ 0) : alpha ζ ζ = 1 := by
  rw [alpha_apply, div_self (OMA.HolomorphicSurface.projPt_den_ne_zero hζ)]

/-- The six components are the projective one-forms γ_j of (7.2). -/
def horizontal (ζ : V) : V →L[ℂ] V :=
  ContinuousLinearMap.id ℂ V - (alpha ζ).smulRight ζ

theorem horizontal_apply (ζ v : V) : horizontal ζ v = v - alpha ζ v • ζ := rfl

theorem horizontal_radial {ζ : V} (hζ : ζ ≠ 0) : horizontal ζ ζ = 0 := by
  simp [horizontal_apply, alpha_self hζ]

theorem horizontal_change_lift {ζ : V} (hζ : ζ ≠ 0) (v : V) (t : ℂ) :
    horizontal ζ (v + t • ζ) = horizontal ζ v := by simp [horizontal_radial hζ]

def heferOne (ζ z : V) : V →L[ℂ] ℂ :=
  (oneForm (alpha ζ z • ζ) z).comp (horizontal ζ)

/-- The antiholomorphic-source-degree-zero component of α² ∧ h. -/
def weightedHefer (ζ z : V) : V →L[ℂ] ℂ := (alpha ζ z)^2 • heferOne ζ z

theorem weightedHefer_horizontal (ζ z : V) (hζ : ζ ≠ 0) : weightedHefer ζ z ζ = 0 := by
  simp [weightedHefer, heferOne, horizontal_radial hζ]

theorem heferOne_apply (ζ z v : V) :
    heferOne ζ z v = normalization⁻¹ *
      ∑ i, numerator (alpha ζ z • ζ) z i * (v i - alpha ζ v * ζ i) := by
  simp [heferOne, oneForm_apply, horizontal_apply]

/-- The degree-zero Koszul component has the projective cubic difference,
with the sign fixed by the vector 2πi z. -/
theorem heferOne_contraction (ζ z : V) :
    heferOne ζ z (normalization • z) = fermatValue z - (alpha ζ z)^3 * fermatValue ζ := by
  have hc := contract_displacement (alpha ζ z • ζ) z
  have hh : horizontal ζ (normalization • z) = -(normalization • (alpha ζ z • ζ - z)) := by
    rw [map_smul, horizontal_apply, ← smul_neg, neg_sub]
  change oneForm _ _ (horizontal ζ _) = _
  rw [hh, map_neg, hc, neg_sub]
  simp only [fermatValue, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]

theorem weightedHefer_cubic (ζ z : V) (hζ : fermatValue ζ = 0) (hz : fermatValue z = 0) :
    weightedHefer ζ z z = 0 := by
  have hc := heferOne_contraction ζ z
  rw [map_smul, smul_eq_mul, hζ, hz, mul_zero, sub_zero] at hc
  simp [weightedHefer, (mul_eq_zero.mp hc).resolve_left normalization_ne]

/-- Restricting the projective Hefer component to the diagonal on the cubic
recovers the actual differential of F on all tangent lifts. -/
theorem weightedHefer_diagonal {ζ : V} (hn : ζ ≠ 0) (hF : fermatValue ζ = 0) (v : V) :
    normalization * weightedHefer ζ ζ v = fderiv ℂ fermatValue ζ v := by
  have hrad : oneForm ζ ζ ζ = 0 := by
    rw [oneForm_apply]
    have hsum : (∑ i, numerator ζ ζ i * ζ i) = 3 * fermatValue ζ := by
      simp only [fermatValue, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by unfold numerator; ring
    rw [hsum, hF, mul_zero, mul_zero]
  simp [weightedHefer, heferOne, alpha_self hn, horizontal_apply, hrad, ← diagonal_derivative]

theorem weightedHefer_holomorphic (ζ v : V) :
    Differentiable ℂ (fun z => weightedHefer ζ z v) := by
  have ha := (alpha ζ).differentiable
  have hpair : Differentiable ℂ (fun z : V => (alpha ζ z • ζ, z)) :=
    (ha.smul_const ζ).prodMk differentiable_id
  have hf := ((oneForm_smooth 1).differentiable (by simp)).comp hpair
  exact (ha.pow 2).mul (hf.clm_apply (differentiable_const (c := horizontal ζ v)))

/-- The antiholomorphic derivative in the evaluation variable vanishes,
in the same real Fréchet normalization used for the diagonal computation. -/
theorem weightedHefer_dbar_target (ζ z v u : V) :
    (fderiv ℝ (fun y => weightedHefer ζ y v) z u + Complex.I *
      fderiv ℝ (fun y => weightedHefer ζ y v) z (Complex.I • u)) / 2 = 0 := by
  rw [((weightedHefer_holomorphic ζ v z).hasFDerivAt.restrictScalars ℝ).fderiv]
  simp only [ContinuousLinearMap.coe_restrictScalars', map_smul, smul_eq_mul,
    ← mul_assoc, Complex.I_mul_I, neg_one_mul, add_neg_cancel, zero_div]

end
end OMA.FermatFourfold.Pham.Hefer.Projective
