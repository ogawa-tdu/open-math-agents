import HodgeSmoothStokes

/-! The official integral is additive in the continuous form on a smooth chain. -/
namespace OMA.SmoothStokes
open OMA.S_wp_hodge_conjecture MeasureTheory
noncomputable section
variable {n k : ℕ}

private theorem integrable_on_smooth_simplex (ω : AmbientForm (HSpace n) k) (hω : Continuous ω)
    {σ : Simplex k (HSpace n)} (hσ : IsSmoothSimplex σ) :
    IntegrableOn (fun x => ω (simplexExtension σ x)
      (fun i => fderiv ℝ (simplexExtension σ) x (Pi.single i 1))) (OMA.S_wp_hodge_conjecture.stdSimplex k) := by
  let e := simplexExtension σ
  have de : ContDiff ℝ (↑(2 : ℕ)) e := by
    simpa only [e,simplexExtension,dif_pos hσ] using hσ.choose_spec.1 2
  have hv : Continuous (fun x : Param k => fun i : Fin k => fderiv ℝ e x (Pi.single i (1 : ℝ))) :=
    continuous_pi fun _ => (de.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hf := ContinuousAlternatingMap.uniformContinuous_toContinuousMultilinearMap.continuous.comp
    (hω.comp de.continuous)
  exact (continuous_eval.comp (hf.prodMk hv)).continuousOn.integrableOn_compact (compact_simplex k)

theorem period_add_of_continuous (a b : AmbientForm (HSpace n) k) (ha : Continuous a) (hb : Continuous b)
    (c : Chain k (HSpace n)) (hc : IsSmoothChain c) :
    period (a + b) c = period a c + period b c := by
  change (∑ s ∈ c.support, (c s : ℂ) * simplexPeriod (a + b) s) =
    (∑ s ∈ c.support, _) + ∑ s ∈ c.support, _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s hs
  have h := hc s (Finsupp.mem_support_iff.mp hs)
  rw [← mul_add]
  exact congrArg ((c s : ℂ) * ·) (integral_add (integrable_on_smooth_simplex a ha h)
    (integrable_on_smooth_simplex b hb h))

end
end OMA.SmoothStokes
