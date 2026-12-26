import HPLMassFiber

/-! The Poincaré–Lelong current of a local defining coordinate z in ℂ × E.

An arbitrary C² metric potential near the support of the test contributes
its smooth curvature.  In every second derivative containing a tangential
direction, the singular part vanishes. -/
noncomputable section
namespace OMA.HodgeLelong
open MeasureTheory Filter Set Metric Complex
open scoped Topology ContDiff


variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {φ w : ℂ × E → ℂ}
variable [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)]

theorem prod_haar (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)] :
    Measure.IsAddHaarMeasure (volume : Measure (ℂ × E)) := by
  rw [Measure.volume_eq_prod]
  infer_instance

theorem normal_log_mass (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    (∫ x : ℂ × E, (Real.log ‖x.1‖ : ℂ) * normalLap φ x) =
      (2 * Real.pi : ℂ) * (∫ y : E, φ (0,y)) := by
  have h := normal_log_integrable (normalLap_smooth hφ).continuous (normalLap_compact hc)
  rw [Measure.volume_eq_prod,integral_prod_symm _ h,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  simp only [normalLap_eq hφ]
  exact log_mass (hφ.comp (contDiff_id.prodMk contDiff_const)) (compact_left hc y)

theorem tangent_log_zero (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (v : E) :
    (∫ x : ℂ × E, (Real.log ‖x.1‖ : ℂ) * directional (0,v) φ x) = 0 := by
  have h := normal_log_integrable (directional_smooth hφ (0,v)).continuous
    (directional_compact hc (0,v))
  rw [Measure.volume_eq_prod,integral_prod _ h]
  apply integral_eq_zero_of_ae
  filter_upwards with z
  have sm : ContDiff ℝ ∞ (fun y => φ (z,y)) :=
    hφ.comp (contDiff_const.prodMk contDiff_id)
  simp only [directional_right hφ,integral_const_mul,
    directional_integral_zero sm (compact_right hc z),mul_zero,Pi.zero_apply]

theorem flat_lelong (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hw : ∀ x ∈ tsupport φ, ContDiffAt ℝ 2 w x) :
    (∫ x : ℂ × E, ((Real.log ‖x.1‖ : ℂ) - (1/2:ℂ)*w x) * normalLap φ x) =
      (2 * Real.pi : ℂ) * (∫ y : E, φ (0,y)) -
      (1/2:ℂ) * (∫ x : ℂ × E, normalLap w x * φ x) := by
  let _ := prod_haar E
  obtain ⟨i₁,j₁,e₁⟩ := directional_ibp_twice hφ hc hw (1,0) (1,0)
  obtain ⟨i₂,j₂,e₂⟩ := directional_ibp_twice hφ hc hw (I,0) (I,0)
  have iw : Integrable (fun x => w x * normalLap φ x) := by
    simp only [normalLap,mul_add]
    exact i₁.add i₂
  have e : (∫ x, w x * normalLap φ x) = ∫ x, normalLap w x * φ x := by
    simp only [normalLap,mul_add,add_mul]
    rw [integral_add i₁ i₂,integral_add j₁ j₂,e₁,e₂]
  have i := normal_log_integrable (normalLap_smooth hφ).continuous (normalLap_compact hc)
  simp only [sub_mul,mul_assoc (1/2:ℂ)]
  rw [integral_sub i (iw.const_mul _),integral_const_mul,normal_log_mass hφ hc,e]

theorem flat_lelong_tangent (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hw : ∀ x ∈ tsupport φ, ContDiffAt ℝ 2 w x) (v : E) (u : ℂ × E) :
    (∫ x : ℂ × E, ((Real.log ‖x.1‖ : ℂ) - (1/2:ℂ)*w x) *
      directional (0,v) (directional u φ) x) =
      -(1/2:ℂ) * (∫ x : ℂ × E, directional u (directional (0,v) w) x * φ x) := by
  let _ := prod_haar E
  obtain ⟨iw,_,e⟩ := directional_ibp_twice hφ hc hw (0,v) u
  have sm := directional_smooth hφ u
  have cp := directional_compact hc u
  have i := normal_log_integrable (directional_smooth sm (0,v)).continuous
    (directional_compact cp (0,v))
  simp only [sub_mul,mul_assoc (1/2:ℂ)]
  rw [integral_sub i (iw.const_mul _),integral_const_mul,tangent_log_zero sm cp,e]
  ring


end OMA.HodgeLelong
