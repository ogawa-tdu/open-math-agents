import PhaseLinking.OverlapQuantile
import PhaseLinking.ScoreMixture
import PhaseLinking.RatioAngle
import PhaseLinking.StarExample

/-! All positive sample sizes from two onwards share a single probability space. -/

namespace PhaseLinking

open MeasureTheory ProbabilityTheory Set
noncomputable section

abbrev couplingLaw := unitIntervalLaw.prod ((stdGaussian ℂ).prod (stdGaussian ℂ))

theorem coupling_ae_good : ∀ᵐ p ∂couplingLaw, p.1 ∈ Ioo 0 1 ∧ (p.2.2/p.2.1).im ≠ 0 := by
  have hu : ∀ᵐ p ∂couplingLaw, p.1 ∈ Ioo 0 1 :=
    measurePreserving_fst.quasiMeasurePreserving.tendsto_ae uniform_ae_interior
  have hw : ∀ᵐ p ∂couplingLaw, (p.2.2/p.2.1).im ≠ 0 :=
    measurePreserving_snd.quasiMeasurePreserving.tendsto_ae gaussian_ratio_ae_im_ne_zero
  exact hu.and hw

theorem gaussian_triangle_one_ae :
    optimizedScore (fun _ : Edge 3 => (1:ℝ)) =ᵐ[noiseLaw 3 1] fun _ => (3:ℝ) := by
  filter_upwards [ae_observations_ne_zero 3 1] with z hz
  exact (one_sample_isGreatest (fun _ => 1) (fun _ => zero_le_one) z (fun i => hz i 0)).csSup_eq.trans
    unit_triangle_weights.1

/-- The common construction has exactly the distribution of the optimized raw-data score. -/
theorem gaussian_triangle_score_law (k : ℕ) :
    (noiseLaw 3 (k+2)).map (optimizedScore (fun _ => 1)) = couplingLaw.map (coupledScore k) := by
  let μ := stdGaussian (SampleRow (k+2))
  let ν := (stdGaussian ℂ).prod (stdGaussian ℂ)
  let f := fun p : SampleRow (k+2) × SampleRow (k+2) × SampleRow (k+2) =>
    scoreOfCos (rowTriangleCos p.1 p.2.1 p.2.2)
  have hf : Measurable f := by unfold f rowTriangleCos; fun_prop
  let hp := rawThreeRows_preserves (k+2)
  have hraw : (noiseLaw 3 (k+2)).map (optimizedScore (fun _ => 1)) =
      (μ.prod (μ.prod μ)).map f := by
    rw [← hp.map_eq, Measure.map_map hf hp.measurable]
    exact congrArg (fun g => (noiseLaw 3 (k+2)).map g) (funext (fun z => raw_triangle_score_eq z))
  let g := fun p : ℝ × ℂ × ℂ => shiftedScore p.1 (p.2.2 / p.2.1)
  have hg : Measurable g := by unfold g shiftedScore angleScore overlapShift; fun_prop
  have hq : Measurable (overlapQuantile k) := by unfold overlapQuantile; fun_prop
  have hcross : Measurable (coupledScore k) := by unfold coupledScore shiftedScore overlapShift angleScore overlapQuantile; fun_prop
  rw [hraw]
  ext A hA
  let B := g ⁻¹' A
  let L := fun r : ℝ => ν (Prod.mk r ⁻¹' B)
  have hL : Measurable L := measurable_measure_prodMk_left (hg hA)
  rw [Measure.map_apply hf hA, Measure.map_apply hcross hA,
    Measure.prod_apply (hf hA), Measure.prod_apply (hcross hA)]
  change _ = ∫⁻ u, L (overlapQuantile k u) ∂unitIntervalLaw
  calc
    _ = ∫⁻ _ : SampleRow (k+2), (∫⁻ u, L (overlapQuantile k u) ∂unitIntervalLaw) ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [gaussian_row_ae_ne_zero (k+1)] with x hx
      let r := fun y : SampleRow (k+2) => ‖inner ℂ x y‖ / (‖x‖ * ‖y‖)
      have hr : Measurable r := by dsimp [r]; fun_prop
      rw [Measure.prod_apply ((hf hA).preimage (by fun_prop))]
      calc
        _ = ∫⁻ y, L (r y) ∂μ := by
          apply lintegral_congr_ae
          filter_upwards [inner_row_ae_ne_zero hx, overlap_ae_mem_Ioo k hx] with y hy hxy
          have h := congrArg (fun ρ : Measure ℝ => ρ A) (conditional_triangle_score_law x y hy hxy.2)
          rw [Measure.map_apply (by unfold rowTriangleCos; fun_prop) hA,
            Measure.map_apply (by unfold shiftedScore angleScore overlapShift; fun_prop) hA] at h
          exact h
        _ = _ := by
          rw [← lintegral_map hL hr, overlap_quantile_law k hx, lintegral_map hL hq]
    _ = _ := by simp [μ]

end
end PhaseLinking
