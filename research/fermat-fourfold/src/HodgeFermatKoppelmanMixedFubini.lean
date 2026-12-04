import HodgeFermatKoppelmanMixedBound
import HodgeFermatKoppelmanFubini
import HodgeFermatKoppelmanStokes

/-! The weak top-degree identity with independently chosen charts for the
source density and the test. Sources outside the test chart give zero by
punctured Stokes, including when they lie over its boundary. -/
namespace OMA.FermatFourfold.Pham.KoppelmanOff
open ResidueCharts Martinelli MeasureTheory Set
noncomputable section
set_option maxRecDepth 4096

theorem lerayChart_mixed_row (A B : ProjectiveChart) {x : V} (hx : x ∈ A.target)
    {φ : V → ℂ} (hφ : ContDiff ℝ 1 φ) (hφs : HasCompactSupport φ) (hφt : tsupport φ ⊆ B.target) :
    (∑ i, ∫ y : V, (1/(Real.pi:ℂ)^4) * (lerayChartForm A B x y
      (fluxTriple (ContinuousLinearEquiv.refl ℂ V) i) * wirtinger φ y i)) =
      (A.transition B).source.indicator
        (fun a => (fderiv ℂ (A.transition B) a).det * φ (A.transition B a)) x := by
  let T := A.transition B
  let c := 1/(Real.pi:ℂ)^4
  let d := (fderiv ℂ T x).det
  let b (i : Fin 4) := fluxTriple (ContinuousLinearEquiv.refl ℂ V) i
  by_cases ht : x ∈ T.source
  · rw [indicator_of_mem ht]
    have hk (i : Fin 4) (y : V) :
        c * (lerayChartForm A B x y (b i) * wirtinger φ y i) =
          d * (c * (lerayChartForm B B (T x) y (b i) * wirtinger φ y i)) := by
      rw [← lerayChartForm_source_overlap A B B ht y]
      change c * (d * lerayChartForm B B (T x) y (b i) * wirtinger φ y i) = _
      ring
    change (∑ i, ∫ y : V, c * (lerayChartForm A B x y (b i) * wirtinger φ y i)) = d * φ (T x)
    simp_rw [hk, integral_const_mul d]
    rw [← Finset.mul_sum]
    exact congrArg (d * ·) (lerayChartForm_chart_dirac B (T.map_source ht).1 hφ hφs hφt)
  · rw [indicator_of_notMem ht]
    have hsep (y : V) (hy : y ∈ tsupport φ) : A.point x ≠ B.point y :=
      fun he => ht (transition_of_point A B hx (hφt hy) he).1
    have hs := lerayChartForm_separated_stokes A B hx (ContinuousLinearEquiv.refl ℂ V)
      hφ hφs hφt hsep
    change (∑ i, ∫ y : V, c * (lerayChartForm A B x y (b i) * wirtinger φ y i)) = 0
    simp_rw [integral_const_mul c]
    rw [← Finset.mul_sum,show (∑ i, ∫ y : V, lerayChartForm A B x y (b i) * wirtinger φ y i) = 0
      from hs,mul_zero]

theorem lerayChart_mixed_pairing_integrable (A B : ProjectiveChart) (i : Fin 4)
    {g : V → ℂ} (hg : Continuous g) (hgs : HasCompactSupport g) (hgt : tsupport g ⊆ A.target)
    {φ : V → ℂ} (hφ : ContDiff ℝ 1 φ) (hφs : HasCompactSupport φ) (hφt : tsupport φ ⊆ B.target) :
    Integrable (fun y : V => (∫ x : V, g x * lerayChartForm A B x y
      (fluxTriple (ContinuousLinearEquiv.refl ℂ V) i)) * wirtinger φ y i) := by
  let K (x y : V) := lerayChartForm A B x y (fluxTriple (ContinuousLinearEquiv.refl ℂ V) i)
  have hI : Integrable (fun p : V × V => g p.1 * K p.1 p.2 * wirtinger φ p.2 i)
      (volume.prod volume) := weighted_joint_integrable (K := K)
    (lerayChartForm_mixed_locallyIntegrable A B _) hg hgs hgt (wirtinger_continuous hφ i)
    (wirtinger_hasCompactSupport hφs i) ((wirtinger_tsupport φ i).trans hφt)
  simpa only [integral_mul_const] using hI.integral_prod_right

theorem lerayChart_mixed_weak (A B : ProjectiveChart)
    {g : V → ℂ} (hg : Continuous g) (hgs : HasCompactSupport g) (hgt : tsupport g ⊆ A.target)
    {φ : V → ℂ} (hφ : ContDiff ℝ 1 φ) (hφs : HasCompactSupport φ) (hφt : tsupport φ ⊆ B.target) :
    (∑ i, ∫ y : V, (1/(Real.pi : ℂ)^4) * ((∫ x : V, g x * lerayChartForm A B x y
      (fluxTriple (ContinuousLinearEquiv.refl ℂ V) i)) * wirtinger φ y i)) =
      ∫ x in (A.transition B).source, g x * (fderiv ℂ (A.transition B) x).det * φ (A.transition B x) := by
  let T := A.transition B
  let K (i : Fin 4) (x y : V) := lerayChartForm A B x y (fluxTriple (ContinuousLinearEquiv.refl ℂ V) i)
  rw [weighted_weak_of_rows K (fun i => lerayChartForm_mixed_locallyIntegrable A B _) hg hgs hgt
    hφ hφs hφt _ (fun _ hx => lerayChart_mixed_row A B hx hφ hφs hφt)]
  rw [← integral_indicator T.open_source.measurableSet]
  apply integral_congr_ae
  exact .of_forall fun x => by
    by_cases hx : x ∈ (A.transition B).source
    · simp only [T,indicator_of_mem hx,mul_assoc]
    · simp only [T,indicator_of_notMem hx,mul_zero]

end
end OMA.FermatFourfold.Pham.KoppelmanOff
