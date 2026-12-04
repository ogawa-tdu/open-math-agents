import HodgeFermatMartinelliRegularized
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! Integration by parts for the antiholomorphic Wirtinger derivative on ℂ⁴,
using the complex bilinear pairing with a compactly supported test function. -/
namespace OMA.FermatFourfold.Pham.Martinelli
open MeasureTheory
noncomputable section

private theorem continuous_direction {φ : V → ℂ} (hφ : ContDiff ℝ 1 φ) (v : V) :
    Continuous fun z => fderiv ℝ φ z v :=
  (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const

theorem wirtinger_continuous {φ : V → ℂ} (hφ : ContDiff ℝ 1 φ) (i : Fin 4) :
    Continuous fun z => wirtinger φ z i :=
  ((continuous_direction hφ _).add (continuous_const.mul (continuous_direction hφ _))).div_const _

theorem wirtinger_hasCompactSupport {φ : V → ℂ} (hc : HasCompactSupport φ) (i : Fin 4) :
    HasCompactSupport fun z => wirtinger φ z i := by
  unfold wirtinger
  simp only [div_eq_mul_inv]
  exact ((hc.fderiv_apply ℝ (Pi.single i 1)).add
    ((hc.fderiv_apply ℝ (Pi.single i Complex.I)).mul_left (f := fun _ => Complex.I))).mul_right

private theorem integral_average {a b : V → ℂ} (ha : Integrable a) (hb : Integrable b) :
    (∫ z, (a z + Complex.I * b z) / 2) = ((∫ z, a z) + Complex.I * ∫ z, b z) / 2 := by
  rw [integral_div, integral_add ha (hb.const_mul _), integral_const_mul]

/-- Integration by parts for the real-coordinate definition of ∂/∂z̄ᵢ. -/
theorem integral_mul_wirtinger_eq_neg {f φ : V → ℂ} (hf : ContDiff ℝ 1 f)
    (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (i : Fin 4) :
    (∫ z, f z * wirtinger φ z i) = - ∫ z, wirtinger f z i * φ z := by
  let A (v : V) (z : V) := f z * fderiv ℝ φ z v
  let B (v : V) (z : V) := fderiv ℝ f z v * φ z
  have hA (v : V) : Integrable (A v) :=
    (hf.continuous.mul (continuous_direction hφ v)).integrable_of_hasCompactSupport
      (hc.fderiv_apply ℝ v).mul_left
  have hB (v : V) : Integrable (B v) :=
    ((continuous_direction hf v).mul hφ.continuous).integrable_of_hasCompactSupport hc.mul_left
  have hfg : Integrable (fun z => f z * φ z) :=
    (hf.continuous.mul hφ.continuous).integrable_of_hasCompactSupport hc.mul_left
  have byParts (v : V) : (∫ z, A v z) = - ∫ z, B v z :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (hB v) (hA v) hfg
      (fun z _ => hf.differentiable one_ne_zero z) (fun z _ => hφ.differentiable one_ne_zero z)
  let u : V := Pi.single i 1
  let v : V := Pi.single i Complex.I
  have left (z : V) : f z * wirtinger φ z i = (A u z + Complex.I * A v z) / 2 := by
    dsimp [A, u, v, wirtinger]
    ring
  have right (z : V) : wirtinger f z i * φ z = (B u z + Complex.I * B v z) / 2 := by
    dsimp [B, u, v, wirtinger]
    ring
  simp_rw [left, right]
  rw [integral_average (hA u) (hA v), integral_average (hB u) (hB v), byParts u, byParts v]
  ring

theorem integral_regularizedCoefficient_wirtinger (ε : ℝ) (hε : 0 < ε) (i : Fin 4)
    {φ : V → ℂ} (hφ : ContDiff ℝ 1 φ) (hs : HasCompactSupport φ) :
    (∫ z, regularizedCoefficient ε i z * wirtinger φ z i) =
      - ∫ z, wirtinger (regularizedCoefficient ε i) z i * φ z :=
  integral_mul_wirtinger_eq_neg (regularizedCoefficient_smooth ε hε i 1) hφ hs i

end
end OMA.FermatFourfold.Pham.Martinelli
