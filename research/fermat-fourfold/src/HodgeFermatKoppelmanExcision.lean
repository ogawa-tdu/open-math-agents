import HodgeFermatKoppelmanTargetTest
import HodgeFermatKoppelmanDilationTest
import HodgeFermatKoppelmanStokes
import HodgeFermatKoppelmanCutoffError

/-! Removing a shrinking neighborhood of the singular point identifies the
distribution on arbitrary compact chart tests with the normalized cutoff flux. -/
namespace OMA.FermatFourfold.Pham.KoppelmanOff
open ResidueCharts KoppelmanGram Martinelli MeasureTheory Filter Set Metric
open scoped Topology
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

private theorem frameDerivative_cont (L : V ≃L[ℂ] V) {f : V → ℂ}
    (hf : ContDiff ℝ 1 f) (i : Fin 4) : Continuous (fun y => frameDerivative L f y i) :=
  (wirtinger_continuous (hf.comp (L.symm.toContinuousLinearMap.restrictScalars ℝ).contDiff) i).comp L.continuous

private theorem frameDerivative_support (L : V ≃L[ℂ] V) {f : V → ℂ}
    (hf : ContDiff ℝ 1 f) (i : Fin 4) : tsupport (fun y => frameDerivative L f y i) ⊆ tsupport f := by
  apply closure_minimal _ (isClosed_tsupport f)
  intro y hy
  by_contra hn
  apply hy
  change wirtinger (f ∘ L.symm) (L y) i = 0
  rw [wirtinger_in_frame (hf.differentiable one_ne_zero y) L]
  simp [directionalWirtinger,fderiv_of_notMem_tsupport ℝ hn]

private theorem positive_coe_tendsto : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] 0) (𝓝[≠] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · exact_mod_cast (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt ht)

/-- The punctured-chart Stokes formula gives an exact equality at every
positive cutoff radius. Local integrability removes the bulk cutoff, while
the annular boundary term supplies the entire value of the distribution. -/
theorem chart_current_of_flux (A : ProjectiveChart) {x : V} (hx : x ∈ A.target)
    (L : V ≃L[ℂ] V) (d : ℂ) {f : V → ℂ} (hf : ContDiff ℝ 1 f)
    (hs : HasCompactSupport f) (ht : tsupport f ⊆ A.target)
    (hflux : Tendsto (fun t : ℂ => ∑ i, ∫ v in unitAnnulus, f (x+t • v) *
      ((d * frameDerivative L fluxCutoff v i) * (((‖t‖ : ℂ)^8 / star t) *
        lerayChartForm A A x (x+t • v) (fluxTriple L i)))) (𝓝[≠] 0) (𝓝 (f x))) :
    (∑ i, ∫ y : V, d * (lerayChartForm A A x y (fluxTriple L i) * frameDerivative L f y i)) = f x := by
  let K (i : Fin 4) (y : V) := lerayChartForm A A x y (fluxTriple L i)
  let D (i : Fin 4) (y : V) := frameDerivative L f y i
  have hK (i : Fin 4) {g : V → ℂ} (hgc : Continuous g) (hg : tsupport g ⊆ tsupport f) :
      Integrable (fun y => d * (K i y * g y)) :=
    (leray_target_test_integrable A hx _ hgc (hs.of_isClosed_subset (isClosed_tsupport g) hg)
      (hg.trans ht)).const_mul _
  have hI (i : Fin 4) := hK i (frameDerivative_cont L hf i) (frameDerivative_support L hf i)
  have hbulk := tendsto_finsetSum Finset.univ fun i _ => fluxCutoff_bulk_limit x (hI i)
  apply tendsto_nhds_unique hbulk
  apply (hflux.comp positive_coe_tendsto).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht'
  have hpos : 0 < t := ht'
  let χ := dilatedTest fluxCutoff x t
  let g (y : V) := (1-χ y) * f y
  have hχ : ContDiff ℝ 1 χ := dilatedTest_smooth _ (fluxCutoff_contDiff 1) x t
  have hg : ContDiff ℝ 1 g := (contDiff_const.sub hχ).mul hf
  have hs' : tsupport g ⊆ tsupport f := tsupport_mul_subset_right
  have hvan : g =ᶠ[𝓝 x] 0 := by
    have hh : ContinuousAt (fun y : V => t⁻¹ • (y-x)) x := by fun_prop
    have hn : ∀ᶠ y in 𝓝 x, t⁻¹ • (y-x) ∈ ball 0 1 :=
      hh.tendsto (by simpa using (ball_mem_nhds (0:V) (by norm_num : (0:ℝ) < 1)))
    filter_upwards [hn] with y hy
    simp [g,χ,dilatedTest,fluxCutoff_one (ball_subset_closedBall hy)]
  have hsub : tsupport g ⊆ A.target \ {x} := by
    intro y hy
    refine ⟨ht (hs' hy),?_⟩
    intro he
    exact (notMem_tsupport_iff_eventuallyEq.mpr hvan) (he ▸ hy)
  have hst := lerayChartForm_off_stokes A hx L hg (hs.of_isClosed_subset (isClosed_tsupport g) hs') hsub
  let bulk (i : Fin 4) (y : V) := (1-χ y) * (d * (K i y * D i y))
  let edge (i : Fin 4) (y : V) := d * (K i y * (f y * frameDerivative L χ y i))
  have hib (i : Fin 4) : Integrable (bulk i) := by
    have h := hK i (g := fun y => (1-χ y)*frameDerivative L f y i)
      ((continuous_const.sub hχ.continuous).mul (frameDerivative_cont L hf i))
      (tsupport_mul_subset_right.trans (frameDerivative_support L hf i))
    exact h.congr (.of_forall fun y => by dsimp [bulk,D]; ring)
  have hie (i : Fin 4) : Integrable (edge i) :=
    hK i (hf.continuous.mul (frameDerivative_cont L hχ i)) tsupport_mul_subset_left
  have hterm (i : Fin 4) : d * (∫ y : V, K i y * frameDerivative L g y i) =
      (∫ y, bulk i y) - ∫ y, edge i y := by
    rw [← integral_const_mul, ← integral_sub (hib i) (hie i)]
    apply integral_congr_ae
    refine .of_forall fun y => ?_
    change d * (K i y * frameDerivative L (fun z => (1-dilatedTest fluxCutoff x t z)*f z) y i) = _
    rw [frameDerivative_excision L hf (fluxCutoff_contDiff 1)]
    dsimp only [bulk,edge,D,χ]
    ring
  have heq : (∑ i, ∫ y, bulk i y) = ∑ i, ∫ y, edge i y := by
    apply sub_eq_zero.mp
    rw [← Finset.sum_sub_distrib]
    simp_rw [← hterm, ← Finset.mul_sum]
    change d * (∑ i, ∫ y : V, lerayChartForm A A x y (fluxTriple L i) * wirtinger (g ∘ L.symm) (L y) i) = 0
    rw [hst,mul_zero]
  change (∑ i, ∫ v in unitAnnulus, _) = ∑ i, ∫ y, bulk i y
  rw [heq]
  apply Finset.sum_congr rfl
  intro i _
  exact (boundary_rescale L (fluxCutoff_contDiff 1) (fluxCutoff_wirtinger_off L)
    f (K i) x hpos i d).symm

/-- The actual Leray form in the tangent Gram frame recovers the value of
every compactly supported C¹ chart test, even across its pole at x. -/
theorem lerayChartForm_tangent_dirac (A : ProjectiveChart) {x : V} (hx : x ∈ A.target)
    {f : V → ℂ} (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f) (ht : tsupport f ⊆ A.target) :
    let L := tangentFrame A hx
    (∑ i, ∫ y : V, (star L.toContinuousLinearMap.det / (Real.pi : ℂ)^4) *
      (lerayChartForm A A x y (fluxTriple L i) * wirtinger (f ∘ L.symm) (L y) i)) = f x :=
  chart_current_of_flux A hx _ _ hf hs ht (lerayChartForm_test_flux A hx (hf.differentiable one_ne_zero))

end
end OMA.FermatFourfold.Pham.KoppelmanOff
