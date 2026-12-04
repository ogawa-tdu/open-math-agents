import HodgeFermatKoppelmanGlobalPrimitive
import HodgeFermatKoppelmanWeakFrame
import HodgeFermatKoppelmanFrameAlgebra
import HodgeFermatMartinelliByParts
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! Recovering the classical coordinate divergence of a regular
three-form from the distributional Koppelman identity. -/
namespace OMA.FermatFourfold.Pham.KoppelmanOff
open ResidueCharts Martinelli MeasureTheory Set Filter
open scoped Topology
noncomputable section
set_option maxRecDepth 4096

private theorem compactProduct {U : Set V} {g φ : V → ℂ} (hg : ContinuousOn g U)
    (hφ : Continuous φ) (hs : HasCompactSupport φ) (ht : tsupport φ ⊆ U) :
    Integrable (fun y => g y * φ y) := by
  apply (integrableOn_iff_integrable_of_support_subset
    ((Function.support_mul_subset_right _ _).trans (subset_tsupport φ))).mp
  exact ((hg.mono ht).mul hφ.continuousOn).integrableOn_compact hs

private theorem contWirtingerOn {U : Set V} (hU : IsOpen U) {g : V → ℂ}
    (hg : ContDiffOn ℝ 1 g U) (i : Fin 4) : ContinuousOn (fun y => wirtinger g y i) U := by
  have hD := hg.continuousOn_fderiv_of_isOpen hU le_rfl
  exact ((hD.clm_apply continuousOn_const).add
    (continuousOn_const.mul (hD.clm_apply continuousOn_const))).div_const _

private theorem localByParts {U : Set V} (hU : IsOpen U) {g φ : V → ℂ}
    (hg : ContDiffOn ℝ 1 g U) (hφ : ContDiff ℝ 1 φ) (hs : HasCompactSupport φ)
    (ht : tsupport φ ⊆ U) (i : Fin 4) :
    (∫ y, g y * wirtinger φ y i) = - ∫ y, wirtinger g y i * φ y := by
  let p (y : V) := g y * φ y
  have hp : ContDiff ℝ 1 p := by
    apply contDiff_iff_contDiffAt.mpr
    intro y
    by_cases hy : y ∈ tsupport φ
    · exact (hg.contDiffAt (hU.mem_nhds (ht hy))).mul hφ.contDiffAt
    · apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with z hz
      simp [p,hz]
  have hp0 : (∫ y, wirtinger p y i) = 0 := by
    have h := integral_mul_wirtinger_eq_neg (f := fun _ => (1:ℂ)) contDiff_const
      hp (show HasCompactSupport p from hs.mul_left) i
    simpa [wirtinger] using h
  have hprod (y : V) : wirtinger p y i = g y * wirtinger φ y i + wirtinger g y i * φ y := by
    by_cases hy : y ∈ tsupport φ
    · dsimp only [p]
      rw [wirtinger_mul ((hg.contDiffAt (hU.mem_nhds (ht hy))).differentiableAt one_ne_zero)
        (hφ.differentiable one_ne_zero y),mul_comm (φ y)]
    · have hn : y ∉ tsupport p := fun h => hy (tsupport_mul_subset_right h)
      simp [wirtinger,fderiv_of_notMem_tsupport ℝ hn,fderiv_of_notMem_tsupport ℝ hy,
        image_eq_zero_of_notMem_tsupport hy]
  have hs' : tsupport (fun z => wirtinger φ z i) ⊆ tsupport φ := by
    apply closure_minimal _ (isClosed_tsupport φ)
    intro y hy
    by_contra hn
    exact hy (by simp [wirtinger, fderiv_of_notMem_tsupport ℝ hn])
  simp_rw [hprod] at hp0
  rw [integral_add (compactProduct hg.continuousOn (wirtinger_continuous hφ i)
      (wirtinger_hasCompactSupport hs i) (hs'.trans ht))
    (compactProduct (contWirtingerOn hU hg i) hφ.continuous hs ht)] at hp0
  exact eq_neg_of_add_eq_zero_left hp0

/-- A weak identity tested by compactly supported functions gives the
pointwise divergence if the four flux coefficients are C¹ on the chart. -/
theorem weak_to_pointwise_divergence {U : Set V} (hU : IsOpen U)
    {g : Fin 4 → V → ℂ} (hg : ∀ i, ContDiffOn ℝ 1 (g i) U) {f : V → ℂ}
    (hf : ContinuousOn f U)
    (hw : ∀ (φ : V → ℂ), ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ U →
      -(∑ i, ∫ y, g i y * wirtinger φ y i) = ∫ y, f y * φ y)
    {y : V} (hy : y ∈ U) : (∑ i, wirtinger (g i) y i) = f y := by
  let D (y : V) := ∑ i, wirtinger (g i) y i
  have hD : ContinuousOn D U := continuousOn_finsetSum _ fun i _ => contWirtingerOn hU (hg i) i
  have hR := hD.sub hf
  have he := hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume)
    (f := fun y => D y - f y) (hR.locallyIntegrableOn hU.measurableSet) (by
      intro ψ hψ hs ht
      let φ (x : V) : ℂ := ψ x
      have hc : ContDiff ℝ 1 φ := Complex.ofRealCLM.contDiff.comp (hψ.of_le (by simp))
      have heq : tsupport φ = tsupport ψ := by
        apply congrArg closure
        ext x
        simp [φ,Function.mem_support]
      have hφs : HasCompactSupport φ := by change IsCompact (tsupport φ); rwa [heq]
      have hφt : tsupport φ ⊆ U := heq ▸ ht
      have hh := hw φ hc hφs hφt
      simp_rw [localByParts hU (hg _) hc hφs hφt] at hh
      rw [Finset.sum_neg_distrib,neg_neg,← integral_finsetSum _
        (fun i _ => compactProduct (contWirtingerOn hU (hg i) i) hc.continuous hφs hφt)] at hh
      simp only [← Finset.sum_mul] at hh
      have hzero := sub_eq_zero.mpr hh
      rw [← integral_sub (compactProduct hD hc.continuous hφs hφt)
        (compactProduct hf hc.continuous hφs hφt)] at hzero
      convert hzero using 1
      apply integral_congr_ae
      exact .of_forall fun x => by simp [Complex.real_smul,D,φ]; ring)
  have he' : (fun y => D y - f y) =ᵐ[volume.restrict U] (fun _ => 0) :=
    (ae_restrict_iff' hU.measurableSet).mpr he
  exact sub_eq_zero.mp (Measure.eqOn_open_of_ae_eq he' hU hR continuousOn_const hy)

/-- In any target chart where the signed flux coordinates of the primitive
are C¹, its weak homotopy identity holds classically on every tangent tuple. -/
theorem dbar_of_weak_identity (B : ProjectiveChart) (u : ProjectiveThreeForm) (f : ProjectiveTopForm)
    (hreg : ∀ i, ContDiffOn ℝ 1
      (fun z => u.chart B z (fluxTriple (ContinuousLinearEquiv.refl ℂ V) i)) B.target)
    (hw : ∀ (φ : V → ℂ), ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ B.target →
      -(∑ i, ∫ y, u.chart B y (fluxTriple (ContinuousLinearEquiv.refl ℂ V) i) *
        wirtinger φ y i) = ∫ y, f.coeff B y * φ y)
    {y : V} (hy : y ∈ B.target) (v : Fin 4 → V) :
    dbarThree (u.chart B) y v = f.coeff B y * ProjectiveChart.antiTopFrame v := by
  rw [dbar_flux_expansion B u hy (fun i =>
    ((hreg i).contDiffAt (B.hol.1.mem_nhds hy)).differentiableAt one_ne_zero),
    weak_to_pointwise_divergence B.hol.1 hreg (f.regular B).continuousOn hw hy]

end
end OMA.FermatFourfold.Pham.KoppelmanOff
