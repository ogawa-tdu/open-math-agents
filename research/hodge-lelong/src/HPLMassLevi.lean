import HPLMassLeviBase

/-! Full sesquilinear Poincaré–Lelong formula in normal coordinates.
The singular matrix has rank one, with the normal-normal entry +2π. -/
noncomputable section
namespace OMA.HodgeLelong
open MeasureTheory Filter Set Metric Complex
open scoped Topology ContDiff

open scoped ComplexConjugate
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {φ w : ℂ × E → ℂ}
variable [FiniteDimensional ℂ E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)]

theorem flat_lelong_levi (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hw : ∀ x ∈ tsupport φ, ContDiffAt ℝ 2 w x) (u v : ℂ × E) :
    (∫ x : ℂ × E, ((Real.log ‖x.1‖ : ℂ) - (1/2:ℂ)*w x) * fourLevi u v φ x) =
      u.1 * conj v.1 * ((2 * Real.pi : ℂ) * (∫ y : E, φ (0,y))) -
      (1/2:ℂ) * (∫ x : ℂ × E, fourLevi u v w x * φ x) := by
  let _ := prod_haar E
  let g := fun x : ℂ × E => (Real.log ‖x.1‖ : ℂ) - (1/2:ℂ)*w x
  have ig (a b : ℂ × E) : Integrable (fun x => g x * directional a (directional b φ) x) := by
    have iw := (directional_ibp_twice hφ hc hw a b).1
    simp only [g,sub_mul,mul_assoc (1/2:ℂ)]
    exact (logHess_integrable hφ hc a b).sub (iw.const_mul _)
  have iw (a b : ℂ × E) : Integrable (fun x => φ x * directional a (directional b w) x) := by
    simp_rw [mul_comm (φ _)]
    exact (directional_ibp_twice hφ hc hw b a).2.1
  have id (a b : ℂ × E) :
      (∫ x, g x * directional a (directional b φ) x) = logHess φ a b -
        (1/2:ℂ) * (∫ x, φ x * directional a (directional b w) x) := by
    obtain ⟨hi,_,e⟩ := directional_ibp_twice hφ hc hw a b
    simp only [g,sub_mul,mul_assoc (1/2:ℂ)]
    rw [integral_sub (logHess_integrable hφ hc a b) (hi.const_mul _),integral_const_mul,e]
    have q : (∫ x, directional b (directional a w) x * φ x) =
        (∫ x, φ x * directional a (directional b w) x) := by
      apply integral_congr_ae
      filter_upwards with x
      by_cases hx : x ∈ tsupport φ
      · rw [directional_comm (hw x hx) b a,mul_comm]
      · have h0 : φ x = 0 := (notMem_tsupport_iff_eventuallyEq.mp hx).eq_of_nhds
        simp [h0]
    rw [q]
    rfl
  simp_rw [mul_comm (fourLevi u v w _)]
  rw [integral_fourLevi ig u v,integral_fourLevi iw u v,← logHess_complex hφ hc]
  simp_rw [id]
  ring


end OMA.HodgeLelong
