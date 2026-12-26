import HPLUnit

/-! The local Poincaré–Lelong formula reduces to the mass of the
logarithm by factoring out an analytic unit. The weight is only
required to be twice continuously differentiable near the origin. -/
noncomputable section
namespace OMA.HodgeLelong
open MeasureTheory Filter Set Metric InnerProductSpace
open Complex (I)
open scoped Topology ContDiff

theorem local_lelong_of_log_mass
    (hmass : ∀ {φ : ℂ → ℂ}, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ z : ℂ, (Real.log ‖z‖ : ℂ) * lap φ z) = (2 * Real.pi : ℂ) * φ 0)
    (hint : ∀ {φ : ℂ → ℂ}, Continuous φ → HasCompactSupport φ →
      Integrable (fun z : ℂ => (Real.log ‖z‖ : ℂ) * φ z))
    {f w : ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0) (hne : analyticOrderAt f 0 ≠ ⊤)
    (hw : ∀ᶠ z in 𝓝 0, ContDiffAt ℝ 2 w z) :
    ∃ U ∈ 𝓝 (0 : ℂ), ∀ ψ : ℂ → ℂ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ U →
      (∫ z, ((Real.log ‖f z‖ : ℂ) - (1/2 : ℂ) * w z) * lap ψ z) =
      (2 * Real.pi : ℂ) * (analyticOrderNatAt f 0 : ℂ) * ψ 0 -
      (1/2 : ℂ) * (∫ z, lap w z * ψ z) := by
  let n := analyticOrderNatAt f 0
  obtain ⟨g,hg,hg0,e⟩ := hf.analyticOrderAt_ne_top.mp hne
  let U := {z : ℂ | f z = z ^ n * g z ∧ AnalyticAt ℂ g z ∧ g z ≠ 0 ∧
    ContDiffAt ℝ 2 w z}
  have hu : U ∈ 𝓝 (0 : ℂ) := by
    filter_upwards [e,hg.eventually_analyticAt,hg.continuousAt.eventually_ne hg0,hw]
      with z hz ha hn hc
    exact ⟨by simpa [n,smul_eq_mul] using hz,ha,hn,hc⟩
  refine ⟨U,hu,?_⟩
  intro ψ hψ hc hs
  have ha (z : ℂ) (hz : z ∈ tsupport ψ) := (hs hz).2.1
  have hn (z : ℂ) (hz : z ∈ tsupport ψ) := (hs hz).2.2.1
  have hd (z : ℂ) (hz : z ∈ tsupport ψ) := (hs hz).2.2.2
  have i₁ := (hint (lap_cont hψ) (lap_compact hc)).const_mul (n : ℂ)
  have i₂ := mul_lap_integrable (g := fun z => (Real.log ‖g z‖ : ℂ)) hψ hc
    fun z hz => ((ha z hz).continuousAt.norm.log (norm_ne_zero_iff.mpr (hn z hz))).ofReal
  have i₃ := (mul_lap_integrable (g := w) hψ hc
    fun z hz => (hd z hz).continuousAt).const_mul (1/2 : ℂ)
  calc
    _ = ∫ z : ℂ, ((n : ℂ) * ((Real.log ‖z‖ : ℂ) * lap ψ z) +
        (Real.log ‖g z‖ : ℂ) * lap ψ z - (1/2 : ℂ) * (w z * lap ψ z)) := by
      apply integral_congr_ae
      filter_upwards [volume.ae_ne (0 : ℂ)] with z hz
      by_cases hp : z ∈ tsupport ψ
      · rw [(hs hp).1,norm_mul,norm_pow, Real.log_mul
          (pow_ne_zero n (norm_ne_zero_iff.mpr hz))
          (norm_ne_zero_iff.mpr (hn z hp)), Real.log_pow]
        push_cast
        ring
      · have h₀ : lap ψ z = 0 :=
          (notMem_tsupport_iff_eventuallyEq.mp (show z ∉ tsupport (lap ψ) from fun h => hp (lap_support ψ h))).eq_of_nhds
        simp [h₀]
    _ = _ := by
      have i₄ : Integrable (fun z : ℂ => (n : ℂ) * ((Real.log ‖z‖ : ℂ) * lap ψ z) +
          (Real.log ‖g z‖ : ℂ) * lap ψ z) := i₁.add i₂
      rw [integral_sub i₄ i₃, integral_add i₁ i₂, integral_const_mul,
          integral_const_mul, hmass hψ hc, unit_log hψ hc ha hn,
          lap_parts hψ hc hd]
      dsimp [n]
      ring

end OMA.HodgeLelong
