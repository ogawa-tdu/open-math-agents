import HPLMassBase

/-! Hessian in the real and imaginary directions of a smoothed logarithm. -/
noncomputable section
namespace OMA.HodgeLelong
open MeasureTheory Filter Set Metric Complex
open scoped Topology ContDiff

variable {t : ℝ}

def den (t : ℝ) (z : ℂ) := t^2 + ‖z‖^2
def softLog (t : ℝ) (z : ℂ) := Real.log (den t z) / 2

theorem den_pos (ht : 0 < t) (z : ℂ) : 0 < den t z := by
  unfold den
  positivity

theorem den_deriv (t : ℝ) (z : ℂ) :
    HasFDerivAt (den t) ((2 * z.re) • reCLM + (2 * z.im) • imCLM) z := by
  have e : den t = fun x : ℂ => t^2 + x.re * x.re + x.im * x.im := by
    funext x
    rw [den,← normSq_eq_norm_sq,normSq_apply,add_assoc]
  rw [e]
  have dr := reCLM.hasFDerivAt (x := z)
  have di := imCLM.hasFDerivAt (x := z)
  convert ((dr.mul dr).const_add (t^2)).add (di.mul di) using 1 <;> try rfl
  ext1 v
  simp [smul_eq_mul]
  ring

theorem den_smooth (t : ℝ) : ContDiff ℝ ∞ (den t) := by
  have e : den t = fun x : ℂ => t^2 + x.re * x.re + x.im * x.im := by
    funext x
    rw [den,← normSq_eq_norm_sq,normSq_apply,add_assoc]
  rw [e]
  exact (contDiff_const.add (reCLM.contDiff.mul reCLM.contDiff)).add
    (imCLM.contDiff.mul imCLM.contDiff)

theorem softLog_smooth (ht : 0 < t) : ContDiff ℝ ∞ (softLog t) :=
  ((den_smooth t).log (fun z => (den_pos ht z).ne')).div_const _

theorem softLog_d (ht : 0 < t) (z v : ℂ) :
    fderiv ℝ (softLog t) z v = (z.re * v.re + z.im * v.im) / den t z := by
  have d := (Real.hasDerivAt_log (den_pos ht z).ne').comp_hasFDerivAt z (den_deriv t z)
  rw [show softLog t = (fun x => (2:ℝ)⁻¹ * (Real.log ∘ den t) x) from funext fun x => by simp [softLog,div_eq_mul_inv,mul_comm]]
  rw [(d.const_mul _).fderiv]
  simp only [smul_apply,add_apply,smul_eq_mul,reCLM_apply,imCLM_apply,div_eq_mul_inv]
  ring

theorem softLog_dd (ht : 0 < t) (z v : ℂ) :
    fderiv ℝ (fun x => fderiv ℝ (softLog t) x v) z v =
      ((v.re*v.re + v.im*v.im) * den t z -
        2 * (z.re * v.re + z.im * v.im)^2) / (den t z)^2 := by
  have d := (((reCLM.hasFDerivAt (x := z)).mul_const v.re).add
    (imCLM.hasFDerivAt.mul_const v.im)).mul
    ((hasDerivAt_inv (den_pos ht z).ne').comp_hasFDerivAt z (den_deriv t z))
  simp only [softLog_d ht,div_eq_mul_inv]
  erw [d.fderiv]
  simp only [smul_apply,add_apply,smul_eq_mul,reCLM_apply,imCLM_apply,Function.comp_apply,Pi.add_apply]
  have := den_pos ht z
  field_simp
  ring

theorem softLog_trace (ht : 0 < t) (z : ℂ) :
    fderiv ℝ (fun x => fderiv ℝ (softLog t) x 1) z 1 +
      fderiv ℝ (fun x => fderiv ℝ (softLog t) x I) z I =
      2*t^2 / (t^2 + ‖z‖^2)^2 := by
  simp only [softLog_dd ht,one_re,one_im,I_re,I_im,den,← normSq_eq_norm_sq,normSq_apply]
  ring

end OMA.HodgeLelong
