import HodgeFermatKoppelmanMovingProfile
import HodgeFermatKoppelmanProfileIntegral
import HodgeFermatKoppelmanFarRegular

/-! First derivatives of the genuine source integral across the diagonal. -/
namespace OMA.FermatFourfold.Pham.KoppelmanOff
open ResidueCharts Martinelli MeasureTheory Filter Set Metric
open scoped Topology
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

private theorem graphPair_filter (A : ProjectiveChart) {x : V} (hx : x ∈ A.target) :
    ∀ᶠ p : V × V in 𝓝 (x,0),
      p.1 ∈ A.target ∧ p.1+p.2 ∈ A.target ∧ secantDen A (p.1+p.2) p.1 ≠ 0 := by
  have c : ContinuousAt (fun p : V × V => (p.1+p.2,p.1)) (x,0) :=
    (continuousAt_fst.add continuousAt_snd).prodMk continuousAt_fst
  have ha : ∀ᶠ p : V × V in 𝓝 (x,0), p.1+p.2 ∈ A.target :=
    (continuousAt_fst.add continuousAt_snd).preimage_mem_nhds (by simpa using A.hol.1.mem_nhds hx)
  have hy : ∀ᶠ p : V × V in 𝓝 (x,0), p.1 ∈ A.target :=
    continuousAt_fst.preimage_mem_nhds (A.hol.1.mem_nhds hx)
  have hd : ∀ᶠ p : V × V in 𝓝 (x,0), secantDen A (p.1+p.2) p.1 ≠ 0 := by
    have hd' : ContinuousAt (fun q : V × V => secantDen A q.1 q.2) (x+0,x) :=
      secantDen_continuousAt A (a := x+0) (by simpa using hx) hx
    have hc : ContinuousAt (fun p : V × V => secantDen A (p.1+p.2) p.1) (x,0) :=
      ContinuousAt.comp (g := fun q : V × V => secantDen A q.1 q.2)
        (f := fun p : V × V => (p.1+p.2,p.1)) (x := (x,0)) hd' c
    exact hc.eventually_ne (by change secantDen A (x+0) x ≠ 0; rw [add_zero]; exact secantDen_self_ne A hx)
  exact hy.and (ha.and hd)

private theorem graphPair_radius (A : ProjectiveChart) {x : V} (hx : x ∈ A.target) :
    ∃ R : ℝ, 0 < R ∧ ∀ y ∈ ball x R, ∀ h ∈ ball (0:V) R,
      y ∈ A.target ∧ y+h ∈ A.target ∧ secantDen A (y+h) y ≠ 0 := by
  let T := {p : V × V | p.1 ∈ A.target ∧ p.1+p.2 ∈ A.target ∧ secantDen A (p.1+p.2) p.1 ≠ 0}
  have ht : T ∈ 𝓝 (x,0) := graphPair_filter A hx
  obtain ⟨R,hR,hball⟩ := Metric.mem_nhds_iff.mp ht
  refine ⟨R,hR,fun y hy h hh => hball (a := (y,h)) ?_⟩
  simpa only [Metric.mem_ball, Prod.dist_eq] using max_lt (mem_ball.mp hy) (mem_ball.mp hh)

/-- Reassemble the translated near and far integrals at any finite order.
The radius controlling derivatives may depend on the order and the center. -/
theorem sameChart_primitive_eval_of_split (A : ProjectiveChart) (n : ℕ)
    {g : V → ℂ} (hg : Continuous g)
    (hs : HasCompactSupport g) (ht : tsupport g ⊆ A.target) {x : V} (hx : x ∈ A.target)
    (b : Fin 3 → V)
    (hprofile : ∃ ε : ℝ, 0 < ε ∧ ∀ r : ℝ, 0 < r → r ≤ ε →
      ContDiffAt ℝ n (fun y => ∫ h in ball (0:V) r,
        (‖h‖^7)⁻¹ • (g (y+h) * graphProfile A b (y,y+h,‖h‖⁻¹ • h))) x)
    (haway : ∀ r : ℝ, 0 < r → ContDiffAt ℝ n (fun y => ∫ h in (ball (0:V) r)ᶜ,
      g (y+h) • lerayChartForm A A (y+h) y) x) :
    ContDiffAt ℝ n (fun y => sourcePrimitive A A g y b) x := by
  obtain ⟨ε,hε,hin⟩ := hprofile
  obtain ⟨R,hR,hpair⟩ := graphPair_radius A hx
  let r := min ε R
  have hr : 0 < r := lt_min hε hR
  let S := ball (0:V) r
  let F (y h : V) := g (y+h) • lerayChartForm A A (y+h) y
  let e := ContinuousAlternatingMap.apply ℝ V ℂ b
  have hnear := hin r hr (min_le_left ..)
  have hfar := e.contDiff.contDiffAt.comp x (haway r hr)
  apply (contDiffAt_const.mul (hnear.add hfar)).congr_of_eventuallyEq
  filter_upwards [ball_mem_nhds x hR] with y hy
  have hyp := (hpair y hy 0 (mem_ball_self hR)).1
  have hi := sourceForm_integrable A A hyp hg hs ht
  have hi' : Integrable (F y) :=
    (measurePreserving_add_left volume y).integrable_comp_of_integrable hi
  change (-(1/(Real.pi:ℂ)^4)) * e (∫ a : V, g a • lerayChartForm A A a y) = _
  rw [← integral_add_left_eq_self (μ := volume) (fun a : V => g a • lerayChartForm A A a y) y]
  change _ * e (∫ h, F y h) = _
  rw [← integral_add_compl (s := S) measurableSet_ball hi', map_add]
  congr 2
  rw [← e.integral_comp_comm (hi'.integrableOn (s := S))]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := (volume : Measure V)) (s := S) measurableSet_ball,
    ae_restrict_of_ae (μ := (volume : Measure V)) (volume.ae_ne (0:V))] with h hh hn
  have hp := hpair y hy h ((ball_subset_ball (min_le_right ε R)) hh)
  have hne : y+h ≠ y := by simpa using hn
  change g (y+h) * lerayChartForm A A (y+h) y b = _
  rw [graphProfile_eq A b hp.2.1 hp.1 hp.2.2 hne, add_sub_cancel_left]
  simp only [Complex.real_smul]
  ring

theorem sameChart_primitive_eval_C1 (A : ProjectiveChart) {g : V → ℂ} (hg : ContDiff ℝ 1 g)
    (hs : HasCompactSupport g) (ht : tsupport g ⊆ A.target) {x : V} (hx : x ∈ A.target)
    (b : Fin 3 → V) :
    ContDiffAt ℝ 1 (fun y => sourcePrimitive A A g y b) x := by
  apply sameChart_primitive_eval_of_split A 1 hg.continuous hs ht hx b
  · apply profileIntegral_C1 (fun q => g q.2.1 * graphProfile A b q)
    intro u hu
    have hne : u ≠ 0 := by rintro rfl; simp at hu
    exact (hg.contDiffAt.comp _ (contDiffAt_fst.comp _ contDiffAt_snd)).mul
      (graphProfile_smoothAt A b hx hne 1)
  · exact fun _ hr => farIntegral_C1 A hg hs ht hx hr

theorem sameChart_primitive_C1 (A : ProjectiveChart) {g : V → ℂ} (hg : ContDiff ℝ 1 g)
    (hs : HasCompactSupport g) (ht : tsupport g ⊆ A.target) {x : V} (hx : x ∈ A.target) :
    ContDiffAt ℝ 1 (sourcePrimitive A A g) x :=
  of_frameEvaluations (sameChart_primitive_eval_C1 A hg hs ht hx)

end
end OMA.FermatFourfold.Pham.KoppelmanOff
