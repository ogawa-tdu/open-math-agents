import HodgeFermatKoppelmanFlux
import HodgeFermatMartinelliCutoff

/-! Exact dilation of the boundary term in a chart of complex dimension four. -/
namespace OMA.FermatFourfold.Pham.KoppelmanOff
open ResidueCharts Martinelli MeasureTheory Filter Set
open scoped Topology
noncomputable section
set_option maxRecDepth 4096

def frameDerivative (L : V ≃L[ℂ] V) (f : V → ℂ) (y : V) (i : Fin 4) :=
  wirtinger (f ∘ L.symm) (L y) i

def dilatedTest (f : V → ℂ) (x : V) (t : ℝ) (y : V) := f (t⁻¹ • (y-x))

theorem dilatedTest_smooth (f : V → ℂ) (hf : ContDiff ℝ 1 f) (x : V) (t : ℝ) :
    ContDiff ℝ 1 (dilatedTest f x t) := by
  have h : ContDiff ℝ 1 (fun y : V => t⁻¹ • (y-x)) := by fun_prop
  exact hf.comp h

theorem frameDerivative_dilation (L : V ≃L[ℂ] V) {χ : V → ℂ} (hc : ContDiff ℝ 1 χ)
    (x y : V) (t : ℝ) (i : Fin 4) :
    frameDerivative L (dilatedTest χ x t) y i =
      (t⁻¹ : ℝ) • frameDerivative L χ (t⁻¹ • (y-x)) i := by
  let R := L.restrictScalars ℝ
  let h (s : V) := t⁻¹ • (s - L x)
  have e : (dilatedTest χ x t) ∘ L.symm = (χ ∘ L.symm) ∘ h := by
    funext s
    change χ (t⁻¹ • (R.symm s-x)) = χ (R.symm (t⁻¹ • (s-R x)))
    rw [map_smul,map_sub,R.symm_apply_apply]
  have e' : L (t⁻¹ • (y-x)) = h (L y) := by
    change R (t⁻¹ • (y-x)) = t⁻¹ • (R y-R x)
    rw [map_smul, map_sub]
  have hd : HasFDerivAt h (t⁻¹ • ContinuousLinearMap.id ℝ V) (L y) :=
    ((hasFDerivAt_id _).sub_const (L x)).const_smul t⁻¹
  have hf : Differentiable ℝ (χ ∘ L.symm) :=
    (hc.comp (L.symm.toContinuousLinearMap.restrictScalars ℝ).contDiff).differentiable one_ne_zero
  have hg := ((hf (h (L y))).hasFDerivAt.comp (L y) hd).fderiv
  unfold frameDerivative wirtinger
  rw [e,e',hg]
  simp only [ContinuousLinearMap.comp_apply, _root_.smul_apply,
    ContinuousLinearMap.id_apply, map_smul, Complex.real_smul]
  ring

theorem frameDerivative_excision (L : V ≃L[ℂ] V) {f χ : V → ℂ} (hf : ContDiff ℝ 1 f)
    (hc : ContDiff ℝ 1 χ) (x y : V) (t : ℝ) (i : Fin 4) :
    frameDerivative L (fun z => (1-dilatedTest χ x t z)*f z) y i =
      (1-dilatedTest χ x t y)*frameDerivative L f y i -
        f y * frameDerivative L (dilatedTest χ x t) y i := by
  let R := L.symm.toContinuousLinearMap.restrictScalars ℝ
  let g := dilatedTest χ x t
  have hgd : Differentiable ℝ (g ∘ L.symm) :=
    ((dilatedTest_smooth χ hc x t).comp R.contDiff).differentiable one_ne_zero
  have hfd : Differentiable ℝ (f ∘ L.symm) := (hf.comp R.contDiff).differentiable one_ne_zero
  have hconst : wirtinger (fun z => 1 - g (L.symm z)) (L y) i =
      -wirtinger (g ∘ L.symm) (L y) i := by
    have h := ((hasFDerivAt_const (1:ℂ) (L y)).sub (hgd (L y)).hasFDerivAt).fderiv
    unfold wirtinger
    change (_ + _ * _) / 2 = -((_ + _ * _) / 2)
    simp only [← Function.comp_def] at h
    rw [show fderiv ℝ (fun z => 1 - g (L.symm z)) (L y) = -fderiv ℝ (g ∘ L.symm) (L y)
      from h.trans (zero_sub _)]
    simp only [_root_.neg_apply]
    ring
  change wirtinger (fun z => (1-g (L.symm z)) * f (L.symm z)) (L y) i = _
  have hp := wirtinger_mul (χ := fun z => 1-g (L.symm z)) (f := f ∘ L.symm)
    (z := L y) ((differentiableAt_const (1:ℂ)).sub (hgd _)) (hfd _) i
  change wirtinger (fun z => (1-g (L.symm z)) * f (L.symm z)) (L y) i = _ at hp
  rw [hp,hconst]
  unfold frameDerivative
  simp only [Function.comp_apply, L.symm_apply_apply]
  ring

theorem integral_translate_dilate (F : V → ℂ) (x : V) {t : ℝ} (ht : 0 < t) :
    (∫ y, F y) = ∫ v, (t^8 : ℝ) • F (x + t • v) := by
  let G (v : V) := F (x+v)
  have hs := Measure.integral_comp_smul_of_nonneg (volume : Measure V) G t (hR := ht.le)
  rw [real_dimension] at hs
  rw [integral_smul, ← integral_add_left_eq_self (μ := volume) F x]
  change _ = _ • ∫ v, G (t • v)
  rw [hs, smul_smul, mul_inv_cancel₀ (pow_ne_zero _ ht.ne'), one_smul]

/-- The exponent eight comes from Haar volume and the factor 1/t from the
target derivative. This change of variables holds for every positive radius. -/
theorem boundary_rescale (L : V ≃L[ℂ] V) {χ : V → ℂ} (hc : ContDiff ℝ 1 χ)
    (hcut : ∀ v ∉ unitAnnulus, ∀ i, frameDerivative L χ v i = 0)
    (f K : V → ℂ) (x : V) {t : ℝ} (ht : 0 < t) (i : Fin 4) (d : ℂ) :
    (∫ y, d * (K y * (f y * frameDerivative L (dilatedTest χ x t) y i))) =
      ∫ v in unitAnnulus, f (x + (t : ℂ) • v) * ((d * frameDerivative L χ v i) *
        (((‖(t : ℂ)‖ : ℂ)^8 / star (t : ℂ)) * K (x + (t : ℂ) • v))) := by
  rw [integral_translate_dilate _ x ht, setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun v hv => by simp [hcut v hv i])]
  apply integral_congr_ae
  refine .of_forall fun v => ?_
  simp only [frameDerivative_dilation L hc, add_sub_cancel_left, smul_smul,
    inv_mul_cancel₀ ht.ne', one_smul, Complex.real_smul, Complex.ofReal_pow,
    Complex.ofReal_inv, Complex.norm_real, Real.norm_of_nonneg ht.le,
    Complex.star_def, Complex.conj_ofReal, Complex.coe_smul]
  ring

end
end OMA.FermatFourfold.Pham.KoppelmanOff
