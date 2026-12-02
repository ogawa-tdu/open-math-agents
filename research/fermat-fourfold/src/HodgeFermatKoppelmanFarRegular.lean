import HodgeFermatKoppelmanIntegralForms

/-! Compact parameter integrals on sets separated from the moving pole. -/
namespace OMA.FermatFourfold.Pham.KoppelmanOff
open ResidueCharts Martinelli MeasureTheory Filter Set Metric
open scoped Topology
noncomputable section
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

local instance : TopologicalSpace (V →L[ℝ] TargetThree) :=
  (inferInstance : SeminormedAddGroup (V →L[ℝ] TargetThree)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

theorem compactIntegral_C1 {F : V × V → TargetThree} {K U : Set V} (hK : IsCompact K)
    (hU : IsOpen U) {x : V} (hx : x ∈ U)
    (hf : ∀ p ∈ K ×ˢ U, ContDiffAt ℝ 1 F p) :
    ContDiffAt ℝ 1 (fun y => ∫ h in K, F (h,y)) x := by
  let D (p : V × V) := fderiv ℝ (fun y => F (p.1,y)) p.2
  have hD (p : V × V) (hp : p ∈ K ×ˢ U) : ContinuousAt D p := by
    let f (q : V × V) (z : V) := F (q.1,z)
    have h : ContDiffAt ℝ 1 (Function.uncurry f) (p,p.2) :=
      (hf p hp).comp _ ((contDiffAt_fst.comp _ contDiffAt_fst).prodMk contDiffAt_snd)
    exact (h.fderiv (g := Prod.snd) (m := 0) contDiffAt_snd (by decide)).continuousAt
  have hDc : ContinuousOn D (K ×ˢ U) := fun p hp => (hD p hp).continuousWithinAt
  have hDk {y : V} (hy : y ∈ U) : ContinuousOn (fun h => D (h,y)) K :=
    hDc.comp (continuousOn_id.prodMk continuousOn_const) fun a ha => ⟨ha,hy⟩
  let J (y : V) := ∫ h in K, D (h,y)
  apply contDiffAt_one_iff.mpr
  refine ⟨J,U,hU.mem_nhds hx,?_,?_⟩
  · intro y hy
    obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hy)
    let B := closedBall y (r/2)
    have hBU : B ⊆ U := (closedBall_subset_ball (show r/2 < r by linarith)).trans hsub
    have hB : B ∈ 𝓝 y := closedBall_mem_nhds _ (by positivity)
    obtain ⟨C,hC⟩ := (hK.prod (isCompact_closedBall y (r/2))).exists_bound_of_continuousOn
      (f := fun p => ‖D p‖) ((continuous_norm.comp_continuousOn hDc).mono (prod_mono Subset.rfl hBU))
    have haek := ae_restrict_mem (μ := (volume : Measure V)) hK.measurableSet
    apply ContinuousAt.continuousWithinAt
    apply continuousAt_of_dominated (bound := fun _ => C)
    · filter_upwards [hU.mem_nhds hy] with z hz using (hDk hz).integrableOn_compact hK |>.aestronglyMeasurable
    · filter_upwards [hB] with z hz
      filter_upwards [haek] with a ha using (le_abs_self _).trans (hC (a,z) ⟨ha,hz⟩)
    · exact integrableOn_const hK.measure_ne_top
    · filter_upwards [haek] with a ha using
        (hD (a,y) ⟨ha,hy⟩).comp (continuousAt_const.prodMk continuousAt_id)
  · intro y hy
    apply hasFDerivAt_compactIntegral volume hK hU hy
    · intro z hz a ha
      exact ((hf (a,z) ⟨ha,hz⟩).continuousAt.comp (f := fun t : V => (t,z))
        (continuousAt_id.prodMk continuousAt_const)).continuousWithinAt
    · intro a ha z hz
      exact ((hf (a,z) ⟨ha,hz⟩).differentiableAt one_ne_zero).comp z
        (hasFDerivAt_prodMk_right (𝕜 := ℝ) a z).differentiableAt
    · exact hDc

private theorem shiftedWeighted_smooth (A : ProjectiveChart) {g : V → ℂ} (hg : ContDiff ℝ 1 g)
    (ht : tsupport g ⊆ A.target) {h y : V} (hy : y ∈ A.target) (hn : h ≠ 0) :
    ContDiffAt ℝ 1 (fun p : V × V => g (p.2+p.1) • lerayChartForm A A (p.2+p.1) p.2) (h,y) := by
  let a (p : V × V) := p.2+p.1
  have ha : ContDiffAt ℝ 1 a (h,y) := contDiffAt_snd.add contDiffAt_fst
  by_cases hmem : a (h,y) ∈ tsupport g
  · have hne : A.point (a (h,y)) ≠ A.point y := by
      intro he
      have h' := congrArg A.coord he
      simp [a,A.coord_point] at h'
      exact hn h'
    have hj := lerayChartForm_jointSmooth A A (ht hmem) hy hne
    have hF := hj.comp (h,y) (f := fun p : V × V => (a p,p.2)) (ha.prodMk contDiffAt_snd)
    exact (hg.contDiffAt.comp (h,y) ha).smul hF
  · apply (contDiffAt_const (c := (0:TargetThree))).congr_of_eventuallyEq
    have H := ha.continuousAt.preimage_mem_nhds (isClosed_tsupport _ |>.isOpen_compl.mem_nhds hmem)
    filter_upwards [H] with p hp
    rw [image_eq_zero_of_notMem_tsupport hp]
    ext v
    simp

/-- After translating the source by the target, the complement of a fixed
ball avoids the singularity. Compact source support gives a common compact
set of offsets for all targets in a neighborhood. -/
theorem farIntegral_C1 (A : ProjectiveChart) {g : V → ℂ} (hg : ContDiff ℝ 1 g)
    (hs : HasCompactSupport g) (ht : tsupport g ⊆ A.target) {x : V} (hx : x ∈ A.target)
    {r : ℝ} (hr : 0 < r) :
    ContDiffAt ℝ 1 (fun y => ∫ h in (ball (0 : V) r)ᶜ,
      g (y+h) • lerayChartForm A A (y+h) y) x := by
  let F (p : V × V) := g (p.2+p.1) • lerayChartForm A A (p.2+p.1) p.2
  let S := (fun p : V × V => p.1-p.2) '' (tsupport g ×ˢ closedBall x 1)
  let K := S \ ball (0:V) r
  have hS : IsCompact S := (hs.prod (isCompact_closedBall x 1)).image (continuous_fst.sub continuous_snd)
  have hK : IsCompact K := hS.diff isOpen_ball
  have hreg : ContDiffAt ℝ 1 (fun y => ∫ h in K, F (h,y)) x := by
    apply compactIntegral_C1 hK A.hol.1 hx
    intro ⟨h,y⟩ hp
    exact shiftedWeighted_smooth A hg ht hp.2 (fun he => hp.1.2 (he ▸ mem_ball_self hr))
  apply hreg.congr_of_eventuallyEq
  filter_upwards [closedBall_mem_nhds x (by norm_num : (0:ℝ)<1)] with y hy
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero isOpen_ball.measurableSet.compl
    (s := K) (fun h hh => hh.2)
  intro h hh
  have ha : y+h ∉ tsupport g := by
    intro hmem
    apply hh.2
    exact ⟨⟨(y+h,y),⟨hmem,hy⟩,by dsimp; abel⟩,hh.1⟩
  rw [image_eq_zero_of_notMem_tsupport ha]
  ext v
  simp

end
end OMA.FermatFourfold.Pham.KoppelmanOff
