import HPLMassDirection

/-! Slicing along the complex normal and the real tangent directions,
including joint integrability of the logarithmic coefficient. -/
noncomputable section
namespace OMA.HodgeLelong
open MeasureTheory Filter Set Metric Complex
open scoped Topology ContDiff


variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {φ w : ℂ × E → ℂ}

def normalLap (φ : ℂ × E → ℂ) (x : ℂ × E) : ℂ :=
  directional (1,0) (directional (1,0) φ) x + directional (I,0) (directional (I,0) φ) x

theorem normalLap_smooth (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (normalLap φ) :=
  (directional_smooth (directional_smooth hφ _) _).add
    (directional_smooth (directional_smooth hφ _) _)

theorem normalLap_compact (hc : HasCompactSupport φ) : HasCompactSupport (normalLap φ) :=
  (directional_compact (directional_compact hc _) _).add
    (directional_compact (directional_compact hc _) _)

theorem directional_left (hφ : ContDiff ℝ ∞ φ) (v z : ℂ) (y : E) :
    directional (v,0) φ (z,y) = directional v (fun w => φ (w,y)) z := by
  have h := ((hφ.differentiable (by simp) (z,y)).hasFDerivAt.comp z
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) z y)).fderiv
  unfold directional
  erw [h]
  rfl

theorem directional_right (hφ : ContDiff ℝ ∞ φ) (v : E) (z : ℂ) (y : E) :
    directional (0,v) φ (z,y) = directional v (fun w => φ (z,w)) y := by
  have h := ((hφ.differentiable (by simp) (z,y)).hasFDerivAt.comp y
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) z y)).fderiv
  unfold directional
  erw [h]
  rfl

theorem normalLap_eq (hφ : ContDiff ℝ ∞ φ) (z : ℂ) (y : E) :
    normalLap φ (z,y) = lap (fun w => φ (w,y)) z := by
  simp only [normalLap,directional_left (directional_smooth hφ _),directional_left hφ]
  rfl

omit [NormedSpace ℝ E] in
theorem compact_left (hc : HasCompactSupport φ) (y : E) :
    HasCompactSupport (fun z => φ (z,y)) := by
  apply HasCompactSupport.of_support_subset_isCompact (hc.isCompact.image continuous_fst)
  exact fun z hz => ⟨(z,y),subset_tsupport φ hz,rfl⟩

omit [NormedSpace ℝ E] in
theorem compact_right (hc : HasCompactSupport φ) (z : ℂ) :
    HasCompactSupport (fun y => φ (z,y)) := by
  apply HasCompactSupport.of_support_subset_isCompact (hc.isCompact.image continuous_snd)
  exact fun y hy => ⟨(z,y),subset_tsupport φ hy,rfl⟩

variable [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)]

theorem normal_log_integrable (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Integrable (fun x : ℂ × E => (Real.log ‖x.1‖ : ℂ) * φ x) := by
  have hz := hc.isCompact.image continuous_fst
  have hy := hc.isCompact.image continuous_snd
  obtain ⟨r,hr⟩ := hz.isBounded.subset_closedBall (0 : ℂ)
  have hs : Prod.fst '' tsupport φ ⊆ ball (0 : ℂ) (|r| + 1) :=
    hr.trans (closedBall_subset_ball (by linarith [le_abs_self r]))
  have h₁ : IntegrableOn (fun z : ℂ => (Real.log ‖z‖ : ℂ)) (Prod.fst '' tsupport φ) :=
    Integrable.ofReal ((log_norm_on (R := |r|+1) (by positivity)).mono_set hs)
  have h₂ : IntegrableOn (fun _ : E => (1 : ℂ)) (Prod.snd '' tsupport φ) :=
    continuousOn_const.integrableOn_compact hy
  have h : IntegrableOn (fun x : ℂ × E => (Real.log ‖x.1‖ : ℂ))
      ((Prod.fst '' tsupport φ) ×ˢ (Prod.snd '' tsupport φ)) := by
    rw [IntegrableOn,Measure.volume_eq_prod,← Measure.prod_restrict]
    simpa only [mul_one] using Integrable.mul_prod h₁ h₂
  refine (integrableOn_iff_integrable_of_support_subset ?_).mp
    (h.mul_continuousOn hφ.continuousOn (hz.prod hy))
  intro x hx
  have ht : x ∈ tsupport φ := subset_tsupport φ (by intro hh; apply hx; simp [hh])
  exact ⟨mem_image_of_mem _ ht,mem_image_of_mem _ ht⟩


end OMA.HodgeLelong
