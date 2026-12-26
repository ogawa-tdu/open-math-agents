import HPLMassFlat

/-! The singular second derivative as a bilinear form. Its values are
determined by the two normal coordinate directions. -/
noncomputable section
namespace OMA.HodgeLelong
open MeasureTheory Filter Set Metric Complex
open scoped Topology ContDiff


variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {φ w : ℂ × E → ℂ}

theorem directional_eq_hessian {x : ℂ × E} (h : ContDiffAt ℝ 2 φ x) (u v : ℂ × E) :
    directional u (directional v φ) x = fderiv ℝ (fderiv ℝ φ) x u v := by
  let A := ContinuousLinearMap.apply ℝ ℂ v
  change fderiv ℝ (A ∘ fderiv ℝ φ) x u = _
  rw [fderiv_comp x A.differentiableAt
    ((h.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)),A.fderiv]
  rfl

theorem directional_comm {x : ℂ × E} (h : ContDiffAt ℝ 2 φ x) (u v : ℂ × E) :
    directional u (directional v φ) x = directional v (directional u φ) x := by
  rw [directional_eq_hessian h,directional_eq_hessian h]
  exact h.isSymmSndFDerivAt (by simp) u v

variable [MeasureSpace E]

def logHess (φ : ℂ × E → ℂ) (u v : ℂ × E) : ℂ :=
  ∫ x : ℂ × E, (Real.log ‖x.1‖ : ℂ) * directional u (directional v φ) x

theorem logHess_comm (hφ : ContDiff ℝ ∞ φ) (u v : ℂ × E) :
    logHess φ u v = logHess φ v u := by
  have h : ContDiff ℝ 2 φ := hφ.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  exact integral_congr_ae (Eventually.of_forall fun x => congrArg
    ((Real.log ‖x.1‖ : ℂ) * ·) (directional_comm (h.contDiffAt (x := x)) u v))

variable [FiniteDimensional ℝ E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

theorem logHess_integrable (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (u v : ℂ × E) :
    Integrable (fun x : ℂ × E =>
      (Real.log ‖x.1‖ : ℂ) * directional u (directional v φ) x) :=
  normal_log_integrable (directional_smooth (directional_smooth hφ v) u).continuous
    (directional_compact (directional_compact hc v) u)

theorem logHess_decompose (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (u v : ℂ × E) :
    logHess φ u v = (u.1.re : ℂ) * logHess φ (1,0) v +
      (u.1.im : ℂ) * logHess φ (I,0) v := by
  have h : u.1.re • ((1,0) : ℂ × E) + u.1.im • ((I,0) : ℂ × E) + (0,u.2) = u := by
    apply Prod.ext
    · simp [Complex.real_smul]
    · simp
  have eq (x : ℂ × E) :
      (Real.log ‖x.1‖ : ℂ) * directional u (directional v φ) x =
      (u.1.re : ℂ) * ((Real.log ‖x.1‖ : ℂ) * directional (1,0) (directional v φ) x) +
      (u.1.im : ℂ) * ((Real.log ‖x.1‖ : ℂ) * directional (I,0) (directional v φ) x) +
      (Real.log ‖x.1‖ : ℂ) * directional (0,u.2) (directional v φ) x := by
    have e := congrArg (fderiv ℝ (directional v φ) x) h.symm
    unfold directional at *
    rw [e,map_add,map_add,map_smul,map_smul,Complex.real_smul,Complex.real_smul]
    ring
  have h₁ := (logHess_integrable hφ hc (1,0) v).const_mul (u.1.re : ℂ)
  have h₂ := (logHess_integrable hφ hc (I,0) v).const_mul (u.1.im : ℂ)
  unfold logHess
  simp_rw [eq]
  erw [integral_add (h₁.add h₂) (logHess_integrable hφ hc (0,u.2) v)]
  simp only [Pi.add_apply]
  rw [integral_add h₁ h₂,integral_const_mul,integral_const_mul,
    tangent_log_zero (directional_smooth hφ v) (directional_compact hc v),add_zero]

theorem logHess_trace (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    logHess φ (1,0) (1,0) + logHess φ (I,0) (I,0) =
      (2 * Real.pi : ℂ) * (∫ y : E, φ (0,y)) := by
  rw [← normal_log_mass hφ hc]
  simp only [normalLap,mul_add]
  exact (integral_add (logHess_integrable hφ hc (1,0) (1,0))
    (logHess_integrable hφ hc (I,0) (I,0))).symm


end OMA.HodgeLelong
