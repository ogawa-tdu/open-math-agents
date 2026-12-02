import HodgeFermatKoppelmanLocalForms
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Differentiating form-valued integrals on compact source sets that stay
inside the region of regularity of the kernel. -/
namespace OMA.FermatFourfold.Pham.KoppelmanOff
open MeasureTheory Set Filter Martinelli
open scoped Topology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

abbrev TargetThree := V [⋀^Fin 3]→L[ℝ] ℂ

local instance : TopologicalSpace (V →L[ℝ] TargetThree) :=
  (inferInstance : SeminormedAddGroup (V →L[ℝ] TargetThree)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

private def fourEvaluation (v : Fin 4 → V) : (V →L[ℝ] TargetThree) →L[ℝ] ℂ :=
  (ContinuousAlternatingMap.apply ℝ V ℂ v).comp
    (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ V ℂ)

/-- A compact source set gives a uniform derivative bound on a small closed
target ball. The source measure can be Lebesgue measure. -/
theorem hasFDerivAt_compactIntegral (μ : Measure V) [IsLocallyFiniteMeasure μ]
    {K U : Set V} (hK : IsCompact K) (hU : IsOpen U) {y : V} (hy : y ∈ U)
    {F : V → V → TargetThree} (hc : ∀ z ∈ U, ContinuousOn (fun a => F a z) K)
    (hd : ∀ a ∈ K, ∀ z ∈ U, DifferentiableAt ℝ (F a) z)
    (hD : ContinuousOn (fun p : V × V => fderiv ℝ (F p.1) p.2) (K ×ˢ U)) :
    HasFDerivAt (fun z => ∫ a in K, F a z ∂μ) (∫ a in K, fderiv ℝ (F a) y ∂μ) y := by
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hy)
  let B := Metric.closedBall y (r/2)
  have hBU : B ⊆ U := (Metric.closedBall_subset_ball (show r/2 < r by linarith)).trans hsub
  have hBy : B ∈ 𝓝 y := Metric.closedBall_mem_nhds y (by positivity)
  have hprod : ContinuousOn (fun p : V × V => fderiv ℝ (F p.1) p.2) (K ×ˢ B) :=
    hD.mono (Set.prod_mono Subset.rfl hBU)
  obtain ⟨C,hC⟩ := (hK.prod (isCompact_closedBall y (r/2))).exists_bound_of_continuousOn
    (f := fun p : V × V => ‖fderiv ℝ (F p.1) p.2‖) (continuous_norm.comp_continuousOn hprod)
  have hDy : ContinuousOn (fun a => fderiv ℝ (F a) y) K :=
    hD.comp (continuousOn_id.prodMk continuousOn_const) (fun a ha => ⟨ha, hy⟩)
  have heim : ∀ᵐ a ∂μ.restrict K, a ∈ K := ae_restrict_mem hK.measurableSet
  let : IsFiniteMeasure (μ.restrict K) := ⟨by simpa using hK.measure_lt_top (μ := μ)⟩
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le (bound := fun _ => C) hBy
  · filter_upwards [hU.mem_nhds hy] with z hz using ((hc z hz).integrableOn_compact hK).aestronglyMeasurable
  · exact (hc y hy).integrableOn_compact hK
  · exact (hDy.integrableOn_compact hK).aestronglyMeasurable
  · filter_upwards [heim] with a ha
    intro z hz
    exact (le_abs_self _).trans (hC (a,z) ⟨ha,hz⟩)
  · exact integrable_const _
  · filter_upwards [heim] with a ha using fun z hz => (hd a ha z (hBU hz)).hasFDerivAt

theorem dbarThree_compactIntegral (μ : Measure V) [IsLocallyFiniteMeasure μ]
    {K U : Set V} (hK : IsCompact K) (hU : IsOpen U) {y : V} (hy : y ∈ U)
    {F : V → V → TargetThree} (hc : ∀ z ∈ U, ContinuousOn (fun a => F a z) K)
    (hd : ∀ a ∈ K, ∀ z ∈ U, DifferentiableAt ℝ (F a) z)
    (hD : ContinuousOn (fun p : V × V => fderiv ℝ (F p.1) p.2) (K ×ˢ U)) (v : Fin 4 → V) :
    dbarThree (fun z => ∫ a in K, F a z ∂μ) y v = ∫ a in K, dbarThree (F a) y v ∂μ := by
  have h := hasFDerivAt_compactIntegral μ hK hU hy hc hd hD
  have hDy : ContinuousOn (fun a => fderiv ℝ (F a) y) K :=
    hD.comp (continuousOn_id.prodMk continuousOn_const) (fun a ha => ⟨ha, hy⟩)
  have hi := ContinuousOn.integrableOn_compact (μ := μ) (f := fun a => fderiv ℝ (F a) y) hK hDy
  let I (u : Fin 4 → V) := fourEvaluation u
  change (I v (fderiv ℝ _ y) + I (fun j => Complex.I • v j) (fderiv ℝ _ y)) / 2 =
    ∫ a in K, (I v (fderiv ℝ (F a) y) + I (fun j => Complex.I • v j) (fderiv ℝ (F a) y)) / 2 ∂μ
  rw [h.fderiv, integral_div]
  let J : (V →L[ℝ] TargetThree) →L[ℝ] ℂ := I v + I (fun j => Complex.I • v j)
  have hcomm : (∫ a in K, J (fderiv ℝ (F a) y) ∂μ) = J (∫ a in K, fderiv ℝ (F a) y ∂μ) :=
    ContinuousLinearMap.integral_comp_comm (𝕜 := ℝ) (E := V →L[ℝ] TargetThree) (Fₗ := ℂ)
      (μ := μ.restrict K) (φ := fun a => fderiv ℝ (F a) y) J hi
  change J (∫ a in K, fderiv ℝ (F a) y ∂μ) / 2 = (∫ a in K, J (fderiv ℝ (F a) y) ∂μ) / 2
  rw [hcomm]

theorem dbar_const_smul (c : ℂ) {F : V → TargetThree} {y : V}
    (hd : DifferentiableAt ℝ F y) (v : Fin 4 → V) :
    dbarThree (fun z => c • F z) y v = c * dbarThree F y v := by
  have he : extDeriv (fun z => c • F z) y = c • extDeriv F y := by
    unfold extDeriv
    rw [fderiv_fun_const_smul hd]
    ext u
    simp [ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  simp only [dbarThree, he, ContinuousAlternatingMap.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

end
end OMA.FermatFourfold.Pham.KoppelmanOff
