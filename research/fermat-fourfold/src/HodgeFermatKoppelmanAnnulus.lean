import HodgeFermatKoppelmanBlowup
import HodgeFermatKoppelmanSingularityBound
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Weak convergence of the rescaled nonlinear kernel on a fixed annulus
in four complex variables. This allows bounded cutoffs and moving directions. -/
namespace OMA.FermatFourfold.Pham.KoppelmanOff
open ResidueCharts Martinelli KoppelmanGram Filter MeasureTheory Metric Set
open scoped Topology
noncomputable section
set_option maxRecDepth 4096

def unitAnnulus : Set V := closedBall 0 2 \ ball 0 1

theorem kernel_annulus_limit (A : ProjectiveChart) {x : V} (hx : x ∈ A.target)
    {U : V → Fin 3 → Homogeneous}
    (hU : ∀ y ∈ A.target, ∀ i, DifferentiableAt ℝ (fun s => U s i) y)
    {ψ : V → ℂ} (hψ : ContinuousOn ψ unitAnnulus) :
    let w := A.lift x
    let S := fderiv ℂ A.lift x
    Tendsto (fun t : ℂ => ∫ v in unitAnnulus, ψ v * (((‖t‖ : ℂ)^8 / star t) *
      polarizedKernel A.pivot w (A.lift (x+t • v)) (star (A.lift (x+t • v))) (U (x+t • v))))
      (𝓝[≠] 0) (𝓝 (∫ v in unitAnnulus, ψ v *
        (profileNumerator A.pivot w w (star (S v)) (U x) / (gram w (S v) : ℂ)^4))) := by
  let w := A.lift x
  let S := fderiv ℂ A.lift x
  let K (y : V) := polarizedKernel A.pivot w (A.lift y) (star (A.lift y)) (U y)
  let a (t : ℂ) := (‖t‖ : ℂ)^8 / star t
  have hA : IsCompact unitAnnulus := (isCompact_closedBall (0 : V) 2).diff isOpen_ball
  have hbounds (v : V) (hv : v ∈ unitAnnulus) : 1 ≤ ‖v‖ ∧ ‖v‖ ≤ 2 := by
    simpa [unitAnnulus, mem_closedBall, mem_ball, and_comm] using hv
  obtain ⟨C,hC,hb⟩ := kernel_target_bound A hx (hU x hx)
  have hT : ∀ᶠ y in 𝓝 x, y ∈ A.target := A.hol.1.mem_nhds hx
  have hnear : ∀ᶠ y in 𝓝 x, y ∈ A.target ∧ (y ≠ x → ‖K y‖ ≤ C / ‖y-x‖^7) :=
    hT.and (eventually_nhdsWithin_iff.mp hb)
  obtain ⟨r,hr,hrB⟩ := Metric.mem_nhds_iff.mp hnear
  have hsmall : ∀ᶠ t : ℂ in 𝓝[≠] 0, t ≠ 0 ∧ ‖t‖ < r/2 := by
    have h : ∀ᶠ t : ℂ in 𝓝[≠] 0, t ∈ ball 0 (r/2) :=
      mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ (by positivity))
    filter_upwards [self_mem_nhdsWithin,h] with t ht ht'
    exact ⟨ht, by simpa [mem_ball] using ht'⟩
  have hy {t : ℂ} (ht : t ≠ 0) (htr : ‖t‖ < r/2) {v : V} (hv : v ∈ unitAnnulus) :
      x+t • v ∈ ball x r ∧ x+t • v ≠ x := by
    have hn := hbounds v hv
    have hv' : v ≠ 0 := norm_pos_iff.mp (by linarith : 0 < ‖v‖)
    constructor
    · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
      nlinarith [mul_le_mul_of_nonneg_left hn.2 (norm_nonneg t)]
    · simp [smul_ne_zero ht hv']
  have hKU {y : V} (hy : y ∈ A.target) (hne : y ≠ x) : ContinuousAt K y := by
    have hlow := chart_lower_bound A x y
    have hg : polarizedGram w (A.lift y) (star (A.lift y)) ≠ 0 := by
      rw [polarizedGram_star]
      exact Complex.ofReal_ne_zero.mpr (by
        have hp := radiusSq_pos (sub_ne_zero.mpr hne)
        dsimp [w]; linarith)
    have hl := (A.hol.2.1 y hy).continuousWithinAt.continuousAt (A.hol.1.mem_nhds hy)
    have hF := (polarizedKernel_jointHol A.pivot w _ _ hg).continuousAt.comp (x := y)
      (f := fun s => (A.lift s, star (A.lift s)))
      (hl.prodMk hl.star)
    exact hF.eval (continuousAt_pi.mpr fun i => (hU y hy i).continuousAt)
  obtain ⟨M,hM⟩ := hA.exists_bound_of_continuousOn hψ
  change Tendsto (fun t : ℂ => ∫ v in unitAnnulus, ψ v * (a t * K (x+t • v))) _ _
  apply tendsto_integral_filter_of_dominated_convergence (fun _ : V => M*C)
  · filter_upwards [hsmall] with t ht
    apply ContinuousOn.aestronglyMeasurable _ hA.measurableSet
    apply hψ.mul (continuousOn_const.mul _)
    intro v hv
    have h := hy ht.1 ht.2 hv
    have hline : ContinuousAt (fun z : V => x+t • z) v := by fun_prop
    exact ((hKU (hrB h.1).1 h.2).comp (f := fun z : V => x+t • z) hline).continuousWithinAt
  · filter_upwards [hsmall] with t ht
    filter_upwards [ae_restrict_mem hA.measurableSet] with v hv
    have h := hy ht.1 ht.2 hv
    have hb' := (hrB h.1).2 h.2
    rw [add_sub_cancel_left, norm_smul, mul_pow] at hb'
    have ht' := norm_pos_iff.mpr ht.1
    have hv' := hbounds v hv
    have ha : ‖a t‖ = ‖t‖^7 := by
      simp [a, pow_succ, ht'.ne']
    rw [norm_mul, norm_mul, ha]
    apply mul_le_mul (hM _ hv) _ (by positivity) (le_trans (norm_nonneg _) (hM _ hv))
    have hpow : 1 ≤ ‖v‖^7 := one_le_pow₀ hv'.1
    have hc := (le_div_iff₀ (by positivity : 0 < ‖t‖^7 * ‖v‖^7)).mp hb'
    nlinarith [mul_le_mul_of_nonneg_left hpow (show 0 ≤ ‖t‖^7 * ‖K (x+t • v)‖ by positivity)]
  · exact integrableOn_const hA.measure_lt_top.ne
  · filter_upwards [ae_restrict_mem hA.measurableSet] with v hv
    have hv' : v ≠ 0 := norm_pos_iff.mp (by linarith [(hbounds v hv).1] : 0 < ‖v‖)
    have hc : ContinuousAt U x := continuousAt_pi.mpr fun i => (hU x hx i).continuousAt
    have hline : ContinuousAt (fun t : ℂ => x+t • v) 0 := by fun_prop
    have hu : ContinuousAt (fun t : ℂ => U (x+t • v)) 0 := hc.comp_of_eq hline (by simp)
    simpa [a,K,w,S] using tendsto_const_nhds.mul (ordinaryKernel_blowup A hx hv' _ hu)

end
end OMA.FermatFourfold.Pham.KoppelmanOff
