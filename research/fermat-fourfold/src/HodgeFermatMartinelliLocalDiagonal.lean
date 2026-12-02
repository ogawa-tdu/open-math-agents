import HodgeFermatMartinelliCurrent

/-! The Bochner–Martinelli diagonal current centered at an arbitrary point in
four complex coordinates, with integration localized to a chart domain. -/
namespace OMA.FermatFourfold.Pham.Martinelli
open MeasureTheory
open scoped Topology
noncomputable section

theorem wirtinger_translate (φ : V → ℂ) (a z : V) (i : Fin 4) :
    wirtinger (fun w => φ (w + a)) z i = wirtinger φ (z + a) i := by
  simp only [wirtinger, fderiv_comp_add_right]

/-- Translation of the test and of Lebesgue volume transports the delta mass
to its center without changing the normalization or the sign. -/
theorem distributional_divergence_at (a : V) {φ : V → ℂ}
    (hφ : ContDiff ℝ 1 φ) (hs : HasCompactSupport φ) :
    -(6 / (Real.pi : ℂ)^4) * (∑ i, ∫ z, coefficient i (z - a) * wirtinger φ z i) = φ a := by
  have hc : ContDiff ℝ 1 (fun z : V => φ (z + a)) :=
    hφ.comp (contDiff_id.add contDiff_const)
  have hs' : HasCompactSupport (fun z : V => φ (z + a)) :=
    hs.comp_homeomorph (Homeomorph.addRight a)
  have htranslate (i : Fin 4) :
      (∫ z, coefficient i (z - a) * wirtinger φ z i) =
        ∫ z, coefficient i z * wirtinger (fun w => φ (w + a)) z i := by
    rw [← integral_add_right_eq_self (fun z => coefficient i (z - a) * wirtinger φ z i) a]
    simp only [add_sub_cancel_right, wirtinger_translate]
  simpa only [htranslate, zero_add] using (distributional_divergence hc hs')

/-- A compactly supported coordinate test whose support lies in the chosen
domain detects the same diagonal current when integrated over that domain. -/
theorem distributional_divergence_on (U : Set V) (a : V) {φ : V → ℂ}
    (hφ : ContDiff ℝ 1 φ) (hs : HasCompactSupport φ) (hU : tsupport φ ⊆ U) :
    -(6 / (Real.pi : ℂ)^4) * (∑ i, ∫ z in U, coefficient i (z - a) * wirtinger φ z i) = φ a := by
  have hrestrict (i : Fin 4) :
      (∫ z in U, coefficient i (z - a) * wirtinger φ z i) =
        ∫ z, coefficient i (z - a) * wirtinger φ z i := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    have hz' : z ∉ tsupport φ := fun h => hz (hU h)
    simp [wirtinger, fderiv_of_notMem_tsupport ℝ hz']
  simpa only [hrestrict] using (distributional_divergence_at a hφ hs)

/-- A test supported in a compact subset of the chart extends by zero as a
globally differentiable test. Values of the input outside the chart are arbitrary. -/
theorem chartTest_zeroExtension {U K : Set V} {f : V → ℂ}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) (hf : ContDiffOn ℝ 1 f U)
    (hvanish : ∀ z ∈ U, z ∉ K → f z = 0) :
    ContDiff ℝ 1 (U.indicator f) ∧ HasCompactSupport (U.indicator f) ∧
      tsupport (U.indicator f) ⊆ K := by
  classical
  have hsupport : tsupport (U.indicator f) ⊆ K := by
    apply closure_minimal _ hK.isClosed
    intro z hz
    by_contra hzK
    apply hz
    by_cases hzU : z ∈ U
    · simpa only [Set.indicator_of_mem hzU] using hvanish z hzU hzK
    · exact Set.indicator_of_notMem hzU _
  refine ⟨contDiff_iff_contDiffAt.mpr (fun z => ?_), hK.of_isClosed_subset (isClosed_tsupport _)
    hsupport, hsupport⟩
  by_cases hz : z ∈ U
  · apply (hf.contDiffAt (hU.mem_nhds hz)).congr_of_eventuallyEq
    filter_upwards [hU.mem_nhds hz] with w hw
    exact Set.indicator_of_mem hw _
  · have hnot : z ∉ tsupport (U.indicator f) := fun h => hz (hKU (hsupport h))
    exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp hnot)

/-- The chart integral can use the original test inside the open set; its
extension to the rest of coordinate space plays no role. -/
theorem distributional_divergence_chartTest {U K : Set V} {f : V → ℂ}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) (hf : ContDiffOn ℝ 1 f U)
    (hvanish : ∀ z ∈ U, z ∉ K → f z = 0) (a : V) (ha : a ∈ U) :
    -(6 / (Real.pi : ℂ)^4) * (∑ i, ∫ z in U, coefficient i (z - a) * wirtinger f z i) =
      f a := by
  classical
  obtain ⟨hc, hs, hsub⟩ := chartTest_zeroExtension hU hK hKU hf hvanish
  have heq (z : V) (hz : z ∈ U) : U.indicator f =ᶠ[𝓝 z] f := by
    filter_upwards [hU.mem_nhds hz] with w hw
    exact Set.indicator_of_mem hw _
  have hint (i : Fin 4) :
      (∫ z in U, coefficient i (z - a) * wirtinger (U.indicator f) z i) =
      ∫ z in U, coefficient i (z - a) * wirtinger f z i := by
    apply setIntegral_congr_fun hU.measurableSet
    intro z hz
    simp only [wirtinger, (heq z hz).fderiv_eq (𝕜 := ℝ)]
  simpa only [hint, Set.indicator_of_mem ha] using
    distributional_divergence_on U a hc hs (hsub.trans hKU)

end
end OMA.FermatFourfold.Pham.Martinelli
