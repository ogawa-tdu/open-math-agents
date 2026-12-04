import HodgeFermatKoppelmanSmoothFar

/-! First-order specializations of the compact and separated integral estimates. -/
namespace OMA.FermatFourfold.Pham.KoppelmanOff
open ResidueCharts Martinelli MeasureTheory Set Metric
noncomputable section

theorem compactIntegral_C1 {F : V × V → TargetThree} {K U : Set V} (hK : IsCompact K)
    (hU : IsOpen U) {x : V} (hx : x ∈ U)
    (hf : ∀ p ∈ K ×ˢ U, ContDiffAt ℝ 1 F p) :
    ContDiffAt ℝ 1 (fun y => ∫ h in K, F (h,y)) x :=
  compactIntegral_CN 1 hK hU hx hf

theorem farIntegral_C1 (A : ProjectiveChart) {g : V → ℂ} (hg : ContDiff ℝ 1 g)
    (hs : HasCompactSupport g) (ht : tsupport g ⊆ A.target) {x : V} (hx : x ∈ A.target)
    {r : ℝ} (hr : 0 < r) :
    ContDiffAt ℝ 1 (fun y => ∫ h in (ball (0 : V) r)ᶜ,
      g (y+h) • lerayChartForm A A (y+h) y) x :=
  farIntegral_CN A 1 hg hs ht hx hr

end
end OMA.FermatFourfold.Pham.KoppelmanOff
