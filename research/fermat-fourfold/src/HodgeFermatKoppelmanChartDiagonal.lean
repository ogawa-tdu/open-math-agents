import HodgeFermatKoppelmanChartCurrent

/-! The actual projective chart kernel on tests supported inside a graph
chart. Integration against a compactly supported source density then
evaluates a two-point test along the diagonal. -/
namespace OMA.FermatFourfold.Pham.KoppelmanOff
open ResidueCharts Martinelli MeasureTheory Set Filter
open scoped Topology
noncomputable section
set_option maxRecDepth 4096

def lerayChartPairing (A : ProjectiveChart) (f : V → ℂ) (x : V) : ℂ :=
  ∑ i, ∫ y in A.target, (1 / (Real.pi : ℂ)^4) *
    (lerayChartForm A A x y (fluxTriple (ContinuousLinearEquiv.refl ℂ V) i) * wirtinger f y i)

/-- Only the values and first derivatives on the chart are used. The test
may even be discontinuous on the complement of its coordinate domain. -/
theorem lerayChartPairing_eq (A : ProjectiveChart) {x : V} (hx : x ∈ A.target)
    {K : Set V} (hK : IsCompact K) (hsub : K ⊆ A.target)
    {f : V → ℂ} (hf : ContDiffOn ℝ 1 f A.target)
    (hv : ∀ y ∈ A.target, y ∉ K → f y = 0) :
    lerayChartPairing A f x = f x := by
  classical
  obtain ⟨hc,hs,ht⟩ := chartTest_zeroExtension A.hol.1 hK hsub hf hv
  let c (i : Fin 4) (y : V) := lerayChartForm A A x y (fluxTriple (ContinuousLinearEquiv.refl ℂ V) i)
  have hr (i : Fin 4) :
      (∫ y in A.target, (1 / (Real.pi : ℂ)^4) * (c i y * wirtinger f y i)) =
      ∫ y : V, (1 / (Real.pi : ℂ)^4) * (c i y * wirtinger (A.target.indicator f) y i) := by
    trans ∫ y in A.target, (1 / (Real.pi : ℂ)^4) * (c i y * wirtinger (A.target.indicator f) y i)
    · apply setIntegral_congr_fun A.hol.1.measurableSet
      intro y hy
      have he : A.target.indicator f =ᶠ[𝓝 y] f := by
        filter_upwards [A.hol.1.mem_nhds hy] with z hz
        exact indicator_of_mem hz _
      simp only [wirtinger, he.fderiv_eq (𝕜 := ℝ)]
    · apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro y hy
      have hout : y ∉ tsupport (A.target.indicator f) := fun h => hy (hsub (ht h))
      simp [wirtinger, fderiv_of_notMem_tsupport ℝ hout]
  change (∑ i, ∫ y in A.target, (1 / (Real.pi : ℂ)^4) * (c i y * wirtinger f y i)) = _
  simp_rw [hr]
  exact (lerayChartForm_chart_dirac A hx hc hs (ht.trans hsub)).trans (indicator_of_mem hx _)

/-- This is an iterated integral with the target paired first. Each source
slice can have its own compact target support. The source carries an arbitrary
locally finite measure and a continuous complex density on its compact set. -/
theorem lerayChartPairing_iterated_diagonal (A : ProjectiveChart)
    (μ : Measure V) [IsLocallyFiniteMeasure μ] {S : Set V} (hS : IsCompact S)
    (hSA : S ⊆ A.target) {ρ : V → ℂ} (hρ : ContinuousOn ρ S)
    {Φ : V × V → ℂ} (hΦ : ContinuousOn Φ (S ×ˢ A.target))
    (hC : ∀ x ∈ S, ContDiffOn ℝ 1 (fun y => Φ (x,y)) A.target)
    (hs : ∀ x ∈ S, ∃ K : Set V, IsCompact K ∧ K ⊆ A.target ∧
      ∀ y ∈ A.target, y ∉ K → Φ (x,y) = 0) :
    IntegrableOn (fun x => ρ x * lerayChartPairing A (fun y => Φ (x,y)) x) S μ ∧
      (∫ x in S, ρ x * lerayChartPairing A (fun y => Φ (x,y)) x ∂μ) =
      ∫ x in S, ρ x * Φ (x,x) ∂μ := by
  have he (x : V) (hx : x ∈ S) : lerayChartPairing A (fun y => Φ (x,y)) x = Φ (x,x) := by
    obtain ⟨K,hK,hsub,hv⟩ := hs x hx
    exact lerayChartPairing_eq A (hSA hx) hK hsub (hC x hx) hv
  have hdiag : ContinuousOn (fun x => ρ x * Φ (x,x)) S :=
    hρ.mul (hΦ.comp (continuousOn_id.prodMk continuousOn_id) (fun x hx => ⟨hx,hSA hx⟩))
  have heq : (fun x => ρ x * lerayChartPairing A (fun y => Φ (x,y)) x) =ᵐ[μ.restrict S]
      (fun x => ρ x * Φ (x,x)) := by
    filter_upwards [ae_restrict_mem hS.measurableSet] with x hx
    rw [he x hx]
  exact ⟨(hdiag.integrableOn_compact hS).congr heq.symm, integral_congr_ae heq⟩

end
end OMA.FermatFourfold.Pham.KoppelmanOff
