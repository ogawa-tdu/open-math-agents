import HodgeFermatMartinelliChangeOfVariables

/-! Splitting the chart formula into its weighted test and cutoff-derivative
terms. The test itself only needs to be continuously differentiable on the chart. -/
namespace OMA.FermatFourfold.Pham.Martinelli
open MeasureTheory Set
noncomputable section

theorem wirtinger_mul {χ f : V → ℂ} {z : V} (hχ : DifferentiableAt ℝ χ z)
    (hf : DifferentiableAt ℝ f z) (i : Fin 4) :
    wirtinger (fun y => χ y * f y) z i = χ z * wirtinger f z i + f z * wirtinger χ z i := by
  simp only [wirtinger, fderiv_fun_mul hχ hf, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
  ring

private theorem tsupport_wirtinger_subset (χ : V → ℂ) (i : Fin 4) :
    tsupport (fun z => wirtinger χ z i) ⊆ tsupport χ := by
  apply closure_minimal _ (isClosed_tsupport χ)
  intro z hz
  by_contra hn
  exact hz (by simp [wirtinger, fderiv_of_notMem_tsupport ℝ hn])

/-- Absolute integrability of each term of the product rule at the diagonal. -/
theorem cutoff_terms_integrable {U : Set V} {χ f : V → ℂ} (hU : IsOpen U)
    (hχ : ContDiff ℝ 1 χ) (hs : HasCompactSupport χ) (hsub : tsupport χ ⊆ U)
    (hf : ContDiffOn ℝ 1 f U) (a : V) (i : Fin 4) :
    IntegrableOn (fun z => coefficient i (z-a) * (χ z * wirtinger f z i)) U ∧
    IntegrableOn (fun z => coefficient i (z-a) * (f z * wirtinger χ z i)) U := by
  have hcov {g : V → ℂ} (hc : Continuous g) (hg : HasCompactSupport g) :
      IntegrableOn (fun z => coefficient i (z-a) * g z) U := by
    have h := integrableOn_coefficient_changeCoordinates (f := id) hU.measurableSet
      Function.injective_id.injOn (fun _ _ => differentiableAt_id) a i hc hg
    simpa [ContinuousLinearMap.det] using h
  have hw : ContinuousOn (fun z => wirtinger f z i) U := by
    have hD := hf.continuousOn_fderiv_of_isOpen hU le_rfl
    exact ((hD.clm_apply continuousOn_const).add
      (continuousOn_const.mul (hD.clm_apply continuousOn_const))).div_const _
  constructor
  · apply hcov _ hs.mul_right
    apply continuous_of_tsupport
    intro z hz
    have hzU := hsub (tsupport_mul_subset_left hz)
    exact hχ.continuous.continuousAt.mul ((hw z hzU).continuousAt (hU.mem_nhds hzU))
  · apply hcov _ (wirtinger_hasCompactSupport hs i).mul_left
    apply continuous_of_tsupport
    intro z hz
    have hzU := hsub (tsupport_wirtinger_subset χ i (tsupport_mul_subset_right hz))
    exact ((hf.continuousOn z hzU).continuousAt (hU.mem_nhds hzU)).mul
      (wirtinger_continuous hχ i).continuousAt

/-- The second sum is the exact local error contributed by differentiating the cutoff. -/
theorem distributional_divergence_cutoff {U : Set V} {χ f : V → ℂ} (hU : IsOpen U)
    (hχ : ContDiff ℝ 1 χ) (hs : HasCompactSupport χ) (hsub : tsupport χ ⊆ U)
    (hf : ContDiffOn ℝ 1 f U) (a : V) (ha : a ∈ U) :
    -(6 / (Real.pi : ℂ)^4) *
      ((∑ i, ∫ z in U, coefficient i (z-a) * (χ z * wirtinger f z i)) +
       (∑ i, ∫ z in U, coefficient i (z-a) * (f z * wirtinger χ z i))) = χ a * f a := by
  have h := distributional_divergence_chartTest (f := fun z => χ z * f z) hU hs hsub
    (hχ.contDiffOn.mul hf) (fun z _ hz => by simp [image_eq_zero_of_notMem_tsupport hz]) a ha
  have hterm (i : Fin 4) :
      (∫ z in U, coefficient i (z-a) * wirtinger (fun y => χ y * f y) z i) =
      (∫ z in U, coefficient i (z-a) * (χ z * wirtinger f z i)) +
      (∫ z in U, coefficient i (z-a) * (f z * wirtinger χ z i)) := by
    obtain ⟨h₁,h₂⟩ := cutoff_terms_integrable hU hχ hs hsub hf a i
    rw [← integral_add h₁ h₂]
    apply setIntegral_congr_fun hU.measurableSet
    intro z hz
    dsimp only
    rw [wirtinger_mul (hχ.differentiable one_ne_zero z)
      ((hf.contDiffAt (hU.mem_nhds hz)).differentiableAt one_ne_zero), mul_add]
  simpa only [hterm, Finset.sum_add_distrib] using h

end
end OMA.FermatFourfold.Pham.Martinelli
