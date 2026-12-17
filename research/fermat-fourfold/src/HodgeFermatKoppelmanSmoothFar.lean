import HodgeFermatKoppelmanIntegralForms
import HodgeFermatKoppelmanSmoothProfileIntegral
import Mathlib.Analysis.Analytic.CPolynomial
import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional

/-! Finite-order differentiation away from the moving pole and transport of
the regularity of a source integral to every projective target chart. -/
namespace OMA.FermatFourfold.Pham.KoppelmanOff
open ResidueCharts Martinelli MeasureTheory Filter Set Metric
open scoped Topology
noncomputable section
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

/-- A compact parameter set supplies a common majorant for the derivatives
through order n, locally in the target. -/
theorem compactIntegral_CN (n : ℕ) {F : V × V → TargetThree} {K U : Set V} (hK : IsCompact K)
    (hU : IsOpen U) {x : V} (hx : x ∈ U)
    (hf : ∀ p ∈ K ×ˢ U, ContDiffAt ℝ n F p) :
    ContDiffAt ℝ n (fun y => ∫ h in K, F (h,y)) x := by
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx)
  have hBU : closedBall x (r/2) ⊆ U :=
    (closedBall_subset_ball (half_lt_self hr)).trans hsub
  have hi : Integrable (fun _ : V => (1 : ℝ)) (volume.restrict K) :=
    integrableOn_const hK.measure_ne_top
  let forget : TargetThree →ₗ[ℝ] MultilinearMap ℝ (fun _ : Fin 3 => V) ℂ :=
    { toFun := fun u => u.toAlternatingMap.toMultilinearMap
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let : FiniteDimensional ℝ TargetThree := FiniteDimensional.of_injective forget (by
    intro u v he
    ext b
    exact congrArg (fun T : MultilinearMap ℝ (fun _ : Fin 3 => V) ℂ => T b) he)
  have h := compactProfileIntegral_CN n (x := x) (s := r/2) (half_pos hr) hK
    (k := fun a => a) measurable_id (ae_restrict_mem (μ := volume) hK.measurableSet) hi
    (fun p => F (p.2,p.1)) (fun p hp =>
      (hf (p.2,p.1) ⟨hp.2,hBU hp.1⟩).comp (f := fun q : V × V => (q.2,q.1)) p
        (contDiffAt_snd.prodMk contDiffAt_fst))
  simpa only [one_smul] using h

private theorem shiftedWeighted_CN (A : ProjectiveChart) (n : ℕ) {g : V → ℂ} (hg : ContDiff ℝ n g)
    (ht : tsupport g ⊆ A.target) {h y : V} (hy : y ∈ A.target) (hn : h ≠ 0) :
    ContDiffAt ℝ n (fun p : V × V => g (p.2+p.1) • lerayChartForm A A (p.2+p.1) p.2) (h,y) := by
  let a (p : V × V) := p.2+p.1
  have ha : ContDiffAt ℝ n a (h,y) := contDiffAt_snd.add contDiffAt_fst
  by_cases hmem : a (h,y) ∈ tsupport g
  · have hne : A.point (a (h,y)) ≠ A.point y := by
      intro he
      have h' := congrArg A.coord he
      simp [a,A.coord_point] at h'
      exact hn h'
    have hj := lerayChartForm_joint_CN A A n (ht hmem) hy hne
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
theorem farIntegral_CN (A : ProjectiveChart) (n : ℕ) {g : V → ℂ} (hg : ContDiff ℝ n g)
    (hs : HasCompactSupport g) (ht : tsupport g ⊆ A.target) {x : V} (hx : x ∈ A.target)
    {r : ℝ} (hr : 0 < r) :
    ContDiffAt ℝ n (fun y => ∫ h in (ball (0 : V) r)ᶜ,
      g (y+h) • lerayChartForm A A (y+h) y) x := by
  let F (p : V × V) := g (p.2+p.1) • lerayChartForm A A (p.2+p.1) p.2
  let S := (fun p : V × V => p.1-p.2) '' (tsupport g ×ˢ closedBall x 1)
  let K := S \ ball (0:V) r
  have hS : IsCompact S := (hs.prod (isCompact_closedBall x 1)).image (continuous_fst.sub continuous_snd)
  have hK : IsCompact K := hS.diff isOpen_ball
  have hreg : ContDiffAt ℝ n (fun y => ∫ h in K, F (h,y)) x := by
    apply compactIntegral_CN n hK A.hol.1 hx
    intro ⟨h,y⟩ hp
    exact shiftedWeighted_CN A n hg ht hp.2 (fun he => hp.1.2 (he ▸ mem_ball_self hr))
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

private theorem pullThree_CN (B A : ProjectiveChart) (n : ℕ) {F : V → TargetThree} {y : V}
    (hy : y ∈ (B.transition A).source) (hF : ContDiffAt ℝ n F (B.transition A y)) :
    ContDiffAt ℝ n (B.pullThree A F) y := by
  apply of_frameEvaluations_order
  intro v
  let T := B.transition A
  let L : TargetThree →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin 3 => V) ℂ :=
    ContinuousAlternatingMap.toContinuousMultilinearMapCLM ℝ
  have hT := B.transition_smoothAt A (n+1) hy
  have hv : ContDiffAt ℝ n (fun z => fun j => fderiv ℝ T z (v j)) y :=
    contDiffAt_pi.mpr fun j => (hT.fderiv_right (m := n) (by norm_cast)).clm_apply contDiffAt_const
  let p (z : V) := (F (T z),fun j => fderiv ℝ T z (v j))
  have hp : ContDiffAt ℝ n p y := (hF.comp y (B.transition_smoothAt A n hy)).prodMk hv
  exact L.analyticAt_uncurry_of_multilinear.contDiffAt.comp (f := p) y hp

theorem sourcePrimitive_CN_of_sameChart (A B : ProjectiveChart) (n : ℕ) {g : V → ℂ}
    (hg : ContDiff ℝ n g) (hs : HasCompactSupport g) (ht : tsupport g ⊆ A.target)
    (hAA : ∀ x ∈ A.target, ContDiffAt ℝ n (sourcePrimitive A A g) x)
    {y : V} (hy : y ∈ B.target) : ContDiffAt ℝ n (sourcePrimitive A B g) y := by
  by_cases hm : B.point y ∈ A.point '' tsupport g
  · obtain ⟨a,ha,he⟩ := hm
    obtain ⟨hov,hval⟩ := transition_of_point B A hy (ht ha) he.symm
    have H := pullThree_CN B A n hov (hAA _ ((B.transition A).map_source hov).1)
    apply H.congr_of_eventuallyEq
    filter_upwards [(B.transition A).open_source.mem_nhds hov] with z hz
    exact (sourcePrimitive_overlap A B A hg.continuous hs ht hz).symm
  · let K := tsupport g
    have hC := hs.image_of_continuousOn ((A.point_smoothOn 1).continuousOn.mono ht)
    let U := B.target ∩ B.point ⁻¹' (A.point '' K)ᶜ
    have hU : IsOpen U := (B.point_smoothOn 1).continuousOn.isOpen_inter_preimage
      B.hol.1 hC.isClosed.isOpen_compl
    have hP := compactIntegral_CN n (F := fun p => g p.1 • lerayChartForm A B p.1 p.2)
      hs hU (show y ∈ U from ⟨hy,hm⟩) (fun p hp =>
        (hg.contDiffAt.comp p contDiffAt_fst).smul
          (lerayChartForm_joint_CN A B n (ht hp.1) hp.2.1 (fun he => hp.2.2 ⟨_,hp.1,he⟩)))
    apply ((contDiffAt_const (c := -(1/(Real.pi:ℂ)^4))).smul hP).congr_of_eventuallyEq
    refine .of_forall fun z => ?_
    unfold sourcePrimitive
    congr 1
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro a ha
    rw [image_eq_zero_of_notMem_tsupport ha]
    ext v
    simp


end
end OMA.FermatFourfold.Pham.KoppelmanOff
