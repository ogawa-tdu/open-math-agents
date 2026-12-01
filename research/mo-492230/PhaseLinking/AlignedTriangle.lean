import PhaseLinking.PhaseUnit
import PhaseLinking.ProjectedPair
import PhaseLinking.RowTriangle

/-! Choose phases for two fixed Gaussian rows so their normalized inner product is real. -/

namespace PhaseLinking

open MeasureTheory ProbabilityTheory
open scoped ComplexConjugate
noncomputable section

private theorem cosine_three_args {a b c : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    Real.cos (a.arg + b.arg + c.arg) = (phaseUnit a * phaseUnit b * phaseUnit c).re := by
  have hang : ((a.arg+b.arg+c.arg : ℝ) : Real.Angle) = ((a*b*c).arg : Real.Angle) := by
    rw [Complex.arg_mul_coe_angle (mul_ne_zero ha hb) hc, Complex.arg_mul_coe_angle ha hb,
      Real.Angle.coe_add, Real.Angle.coe_add]
  have hcos := congrArg Real.Angle.cos hang
  rw [Real.Angle.cos_coe, Real.Angle.cos_coe, Complex.cos_arg (mul_ne_zero (mul_ne_zero ha hb) hc)] at hcos
  rw [← phaseUnit_mul a b, ← phaseUnit_mul (a*b) c]
  simpa only [phaseUnit, Complex.div_ofReal_re] using hcos

private theorem phaseUnit_div_norm (a : ℂ) {r : ℝ} (hr : 0 < r) :
    phaseUnit ((r : ℂ)⁻¹ * a) = phaseUnit a := by
  rw [phaseUnit_mul]
  have hr' : phaseUnit ((r : ℂ)⁻¹) = 1 := by
    simp [phaseUnit, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, hr.ne']
  rw [hr', one_mul]

/-- Normalize and align two fixed rows, recording both changes of phase. -/
theorem aligned_projection_rows {m : ℕ} (x y : SampleRow m) (hxy : inner ℂ x y ≠ 0) :
    ∃ u v : SampleRow m, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧
      inner ℂ u v = ((‖inner ℂ x y‖ / (‖x‖*‖y‖) : ℝ) : ℂ) ∧
      ∀ z, phaseUnit (inner ℂ u z) = phaseUnit (inner ℂ x z) ∧
        phaseUnit (inner ℂ v z) = phaseUnit (inner ℂ x y) * phaseUnit (inner ℂ y z) := by
  let a := inner ℂ x y
  have ha : a ≠ 0 := hxy
  have hx : x ≠ 0 := fun h => hxy (by simp [h])
  have hy : y ≠ 0 := fun h => hxy (by simp [h])
  let u := (‖x‖ : ℂ)⁻¹ • x
  let v := (conj (phaseUnit a)) • ((‖y‖ : ℂ)⁻¹ • y)
  have hphase : ‖phaseUnit a‖ = 1 := by simp [phaseUnit, ha]
  refine ⟨u, v, by simp [u, norm_smul, hx], by simp [v, norm_smul, hphase, hy], ?_, ?_⟩
  · have he : conj (phaseUnit a) * a = (‖a‖ : ℂ) := by
      rw [phaseUnit, map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div, Complex.conj_mul']
      field_simp [ha]
    simp only [u, v, inner_smul_left, inner_smul_right, map_inv₀, Complex.conj_ofReal,
      Complex.ofReal_div, Complex.ofReal_mul]
    change conj (phaseUnit a) * ((‖y‖ : ℂ)⁻¹ * ((‖x‖ : ℂ)⁻¹ * a)) = _
    calc
      _ = (conj (phaseUnit a) * a) / ((‖x‖ : ℂ) * (‖y‖ : ℂ)) := by
        rw [div_eq_mul_inv, mul_inv_rev]
        ring
      _ = _ := by rw [he]
  · intro z
    have hp : phaseUnit (conj (conj (phaseUnit a))) = phaseUnit a := by
      simp [phaseUnit, ha]
    constructor
    ·
      simp only [u, inner_smul_left, map_inv₀, Complex.conj_ofReal]
      exact phaseUnit_div_norm _ (norm_pos_iff.mpr hx)
    ·
      simp only [v, inner_smul_left, map_inv₀, Complex.conj_ofReal, phaseUnit_mul, hp]
      rw [← phaseUnit_mul ((‖y‖ : ℂ)⁻¹), phaseUnit_div_norm _ (norm_pos_iff.mpr hy)]

/-- Align the fixed rows without changing their closure-phase payoff. -/
theorem aligned_triangle_rows {m : ℕ} (x y : SampleRow m) (hxy : inner ℂ x y ≠ 0) :
    ∃ u v : SampleRow m, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧
      inner ℂ u v = ((‖inner ℂ x y‖ / (‖x‖*‖y‖) : ℝ) : ℂ) ∧
      (∀ᵐ z ∂stdGaussian (SampleRow m),
        rowTriangleCos x y z = phaseProduct (inner ℂ u z) (inner ℂ v z)) := by
  obtain ⟨u,v,hu,hv,huv,hp⟩ := aligned_projection_rows x y hxy
  refine ⟨u,v,hu,hv,huv,?_⟩
  have hx : x ≠ 0 := fun h => hxy (by simp [h])
  have hy : y ≠ 0 := fun h => hxy (by simp [h])
  filter_upwards [inner_row_ae_ne_zero hx, inner_row_ae_ne_zero hy] with z hxz hyz
  have hzx : inner ℂ z x ≠ 0 := by simpa only [← inner_conj_symm x z, map_ne_zero] using hxz
  rw [rowTriangleCos, cosine_three_args hxy hyz hzx, phaseProduct, (hp z).1, (hp z).2,
    conj_phaseUnit, inner_conj_symm]
  congr 1
  ring

end
end PhaseLinking
