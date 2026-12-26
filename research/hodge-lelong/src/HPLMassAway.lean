import HPLMassUnit

/-! Integration of the complex Hessian against smooth local weights. -/
noncomputable section
namespace OMA.HodgeLelong
open MeasureTheory Filter Set Metric Complex
open scoped Topology ContDiff

open scoped ComplexConjugate
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {φ w : ℂ × E → ℂ}
variable [FiniteDimensional ℂ E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)]

theorem fourLevi_parts (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hw : ∀ x ∈ tsupport φ, ContDiffAt ℝ 2 w x) (u v : ℂ × E) :
    Integrable (fun x => w x * fourLevi u v φ x) ∧
    (∫ x, w x * fourLevi u v φ x) = ∫ x, fourLevi u v w x * φ x := by
  let _ := prod_haar E
  have ig (a b : ℂ × E) := (directional_ibp_twice hφ hc hw a b).1
  have iw (a b : ℂ × E) : Integrable (fun x => φ x * directional a (directional b w) x) := by
    simp_rw [mul_comm (φ _)]
    exact (directional_ibp_twice hφ hc hw b a).2.1
  have eq (a b : ℂ × E) : (∫ x, w x * directional a (directional b φ) x) =
      ∫ x, φ x * directional a (directional b w) x := by
    rw [(directional_ibp_twice hφ hc hw a b).2.2]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ tsupport φ
    · rw [directional_comm (hw x hx) b a,mul_comm]
    · have h0 : φ x = 0 := (notMem_tsupport_iff_eventuallyEq.mp hx).eq_of_nhds
      simp [h0]
  constructor
  · simp only [fourLevi,mul_add,mul_left_comm (w _) I,mul_sub (w _)]
    exact ((ig u v).add (ig (I • u) (I • v))).add
      (((ig u (I • v)).sub (ig (I • u) v)).const_mul I)
  · simp_rw [mul_comm (fourLevi u v w _)]
    rw [integral_fourLevi ig u v,integral_fourLevi iw u v]
    simp_rw [eq]

theorem lelong_away {g : ℂ × E → ℂ} {U : Set (ℂ × E)}
    (ho : IsOpen U) (hg : DifferentiableOn ℂ g U) (hn : ∀ x ∈ tsupport φ, g x ≠ 0)
    (hs : tsupport φ ⊆ U) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hw : ∀ x ∈ tsupport φ, ContDiffAt ℝ 2 w x) (u v : ℂ × E) :
    (∫ x, ((Real.log ‖g x‖ : ℂ) - (1/2:ℂ)*w x) * fourLevi u v φ x) =
      -(1/2:ℂ) * (∫ x, fourLevi u v w x * φ x) := by
  obtain ⟨ig,eg⟩ := fourLevi_parts hφ hc
    (fun x hx => smooth_log_unit ho hg (hs hx) (hn x hx)) u v
  obtain ⟨iw,ew⟩ := fourLevi_parts hφ hc hw u v
  have z : (∫ x, fourLevi u v (fun y => (Real.log ‖g y‖ : ℂ)) x * φ x) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards with x
    by_cases hx : x ∈ tsupport φ
    · rw [fourLevi_log_unit ho hg (hs hx) (hn x hx),zero_mul];rfl
    · have h0 : φ x = 0 := (notMem_tsupport_iff_eventuallyEq.mp hx).eq_of_nhds
      rw [h0,mul_zero];rfl
  simp only [sub_mul,mul_assoc (1/2:ℂ)]
  rw [integral_sub ig (iw.const_mul _),integral_const_mul,eg,z,ew]
  ring


end OMA.HodgeLelong
