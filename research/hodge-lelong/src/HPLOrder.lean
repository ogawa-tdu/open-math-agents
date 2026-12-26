import HPLOrderBase
import HPLMass

/-! The local Poincaré–Lelong formula on a complex line, with
arbitrary finite vanishing order and a local metric weight. -/
noncomputable section
namespace OMA.HodgeLelong
open MeasureTheory Filter Set Metric InnerProductSpace
open Complex (I)
open scoped Topology ContDiff

theorem local_lelong {f w : ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0) (hne : analyticOrderAt f 0 ≠ ⊤)
    (hw : ∀ᶠ z in 𝓝 0, ContDiffAt ℝ 2 w z) :
    ∃ U ∈ 𝓝 (0 : ℂ), ∀ ψ : ℂ → ℂ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ U →
      (∫ z, ((Real.log ‖f z‖ : ℂ) - (1/2 : ℂ) * w z) * lap ψ z) =
      (2 * Real.pi : ℂ) * (analyticOrderNatAt f 0 : ℂ) * ψ 0 -
      (1/2 : ℂ) * (∫ z, lap w z * ψ z) :=
  local_lelong_of_log_mass (fun h c => log_mass h c)
    (fun h c => log_mul_integrable h c) hf hne hw

end OMA.HodgeLelong
