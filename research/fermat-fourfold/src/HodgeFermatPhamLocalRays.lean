import HodgeFermatSymmetry
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Local normal map of Degtyarev–Shimada, Lemma 3.3, for the cubic and
the positive phase. In the oriented parameter on the broken real line the
lower ray runs inwards and the upper ray runs outwards. -/
namespace OMA.FermatFourfold.Pham.LocalRays
noncomputable section

def eta : ℂ := ⟨1 / 2, Real.sqrt 3 / 2⟩

theorem eta_eq_phase : eta = -cubicRoot ^ 2 := by
  have harg : (2 * (Real.pi : ℂ) * Complex.I / 3) =
      ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have hc : Real.cos (2 * Real.pi / 3) = - (1 / 2 : ℝ) := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
      Real.cos_pi_sub, Real.cos_pi_div_three]
  have hs : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
      Real.sin_pi_sub, Real.sin_pi_div_three]
  have hroot : cubicRoot = (⟨-(1/2), Real.sqrt 3 / 2⟩ : ℂ) := by
    rw [cubicRoot, harg]
    apply Complex.ext <;>
      simp only [Complex.exp_re, Complex.exp_im, Complex.mul_I_re, Complex.mul_I_im,
        Complex.ofReal_re, Complex.ofReal_im, neg_zero, Real.exp_zero, one_mul, hc, hs]
  rw [hroot, pow_two]
  apply Complex.ext <;> simp [eta, Complex.mul_re, Complex.mul_im] <;>
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

theorem conj_eta_eq_phase : (starRingEnd ℂ) eta = -cubicRoot := by
  have he : (starRingEnd ℂ) eta = 1 - eta := by
    apply Complex.ext <;> norm_num [eta]
  rw [he, eta_eq_phase]
  linear_combination cubicRoot_character

/-- Twice the unit-speed parameter of the oriented chain
`H(π/3) − H(−π/3)`. -/
def cone (x : ℝ) : ℂ := ⟨|x|, Real.sqrt 3 * x⟩

theorem cone_nonneg {x : ℝ} (hx : 0 ≤ x) : cone x = (2*x : ℝ) • eta := by
  apply Complex.ext <;> simp [cone, eta, abs_of_nonneg hx, Complex.real_smul] <;> ring

theorem cone_nonpos {x : ℝ} (hx : x ≤ 0) :
    cone x = (-2*x : ℝ) • (starRingEnd ℂ) eta := by
  apply Complex.ext <;> simp [cone, eta, abs_of_nonpos hx, Complex.real_smul] <;> ring

/-- The graph equation `z' − η z` pulled back to two oriented cone parameters. -/
def normal (z : ℂ) : ℂ := cone z.im - eta * cone z.re

theorem normal_re (z : ℂ) : (normal z).re = |z.im| + (3*z.re - |z.re|)/2 := by
  simp [normal, cone, eta, Complex.mul_re]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
    congrArg (fun s : ℝ => s*z.re) (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3))]

theorem normal_im (z : ℂ) :
    (normal z).im = Real.sqrt 3 * (z.im - (z.re + |z.re|)/2) := by
  simp [normal, cone, eta, Complex.mul_im]
  ring

/-- The straight homotopy joins the identity of the oriented real parameter
plane to the normal map of the two rays. -/
def straight (a : ℝ) (z : ℂ) : ℂ := (1-a) • z + a • normal z

theorem continuous_straight : Continuous (fun p : ℝ × ℂ => straight p.1 p.2) := by
  have hc : Continuous cone := by
    have he : cone = fun x : ℝ => (↑|x| : ℂ) + (↑(Real.sqrt 3*x) : ℂ) * Complex.I :=
      funext fun x => (Complex.re_add_im (cone x)).symm
    rw [he]
    fun_prop
  unfold straight normal
  fun_prop

theorem straight_eq_zero_iff (a : Set.Icc (0 : ℝ) 1) (z : ℂ) :
    straight a.val z = 0 ↔ z = 0 := by
  constructor
  · intro hz
    have hr := congrArg Complex.re hz
    have hi := congrArg Complex.im hz
    simp only [straight, Complex.add_re, Complex.add_im, Complex.real_smul,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, add_zero, Complex.zero_re, Complex.zero_im,
      normal_re, normal_im] at hr hi
    have ha := a.property
    by_cases hx : 0 < z.re
    · rw [abs_of_pos hx] at hr
      nlinarith [mul_nonneg ha.1 (abs_nonneg z.im)]
    · have hx' := le_of_not_gt hx
      rw [abs_of_nonpos hx'] at hi hr
      have hc : 0 < 1-a.val + a.val * Real.sqrt 3 := by
        nlinarith [mul_nonneg ha.1 (show 0 ≤ Real.sqrt 3 - 1 by
          nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3])]
      have hy : z.im = 0 := (mul_eq_zero.mp
        (show (1-a.val + a.val * Real.sqrt 3)*z.im = 0 by linear_combination hi)).resolve_left
          hc.ne'
      rw [hy, abs_zero] at hr
      have hre : z.re = 0 := (mul_eq_zero.mp
        (show (1+a.val)*z.re = 0 by linear_combination hr)).resolve_left (by linarith [ha.1])
      exact Complex.ext hre hy
  · rintro rfl
    simp [straight, normal, cone, Complex.ext_iff]

end
end OMA.FermatFourfold.Pham.LocalRays
