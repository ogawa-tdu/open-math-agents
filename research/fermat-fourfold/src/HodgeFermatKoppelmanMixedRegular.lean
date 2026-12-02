import HodgeFermatKoppelmanPrimitiveRegular
import Mathlib.Analysis.Analytic.CPolynomial

/-! Regularity of the actual source primitive in an arbitrary target chart.
On a source overlap it is the pullback of the same-chart integral. Away
from the compact source support the joint kernel is regular. -/
namespace OMA.FermatFourfold.Pham.KoppelmanOff
open ResidueCharts Martinelli MeasureTheory Filter Set
open scoped Topology
noncomputable section
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

private theorem pullThree_C1 (B A : ProjectiveChart) {F : V → TargetThree} {y : V}
    (hy : y ∈ (B.transition A).source) (hF : ContDiffAt ℝ 1 F (B.transition A y)) :
    ContDiffAt ℝ 1 (B.pullThree A F) y := by
  apply of_frameEvaluations
  intro v
  let T := B.transition A
  let L : TargetThree →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin 3 => V) ℂ :=
    ContinuousAlternatingMap.toContinuousMultilinearMapCLM ℝ
  have hT := B.transition_smoothAt A 2 hy
  have hv : ContDiffAt ℝ 1 (fun z => fun j => fderiv ℝ T z (v j)) y :=
    contDiffAt_pi.mpr fun j => (hT.fderiv_right (m := 1) (by decide)).clm_apply contDiffAt_const
  let p (z : V) := (F (T z),fun j => fderiv ℝ T z (v j))
  have hp : ContDiffAt ℝ 1 p y := (hF.comp y (B.transition_smoothAt A 1 hy)).prodMk hv
  exact L.analyticAt_uncurry_of_multilinear.contDiffAt.comp (f := p) y hp

theorem sourcePrimitive_C1_of_sameChart (A B : ProjectiveChart) {g : V → ℂ}
    (hg : ContDiff ℝ 1 g) (hs : HasCompactSupport g) (ht : tsupport g ⊆ A.target)
    (hAA : ∀ x ∈ A.target, ContDiffAt ℝ 1 (sourcePrimitive A A g) x)
    {y : V} (hy : y ∈ B.target) : ContDiffAt ℝ 1 (sourcePrimitive A B g) y := by
  by_cases hm : B.point y ∈ A.point '' tsupport g
  · obtain ⟨a,ha,he⟩ := hm
    obtain ⟨hov,hval⟩ := transition_of_point B A hy (ht ha) he.symm
    have H := pullThree_C1 B A hov (hAA _ ((B.transition A).map_source hov).1)
    apply H.congr_of_eventuallyEq
    filter_upwards [(B.transition A).open_source.mem_nhds hov] with z hz
    exact (sourcePrimitive_overlap A B A hg.continuous hs ht hz).symm
  · let K := tsupport g
    have hC := hs.image_of_continuousOn ((A.point_smoothOn 1).continuousOn.mono ht)
    let U := B.target ∩ B.point ⁻¹' (A.point '' K)ᶜ
    have hU : IsOpen U := (B.point_smoothOn 1).continuousOn.isOpen_inter_preimage
      B.hol.1 hC.isClosed.isOpen_compl
    have hP := compactIntegral_C1 (F := fun p => g p.1 • lerayChartForm A B p.1 p.2)
      hs hU (show y ∈ U from ⟨hy,hm⟩) (fun p hp =>
        (hg.contDiffAt.comp p contDiffAt_fst).smul
          (lerayChartForm_jointSmooth A B (ht hp.1) hp.2.1 (fun he => hp.2.2 ⟨_,hp.1,he⟩)))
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

/-- The source-integrated projective kernel is C¹ throughout any target
chart, including where it meets the integration support. -/
theorem sourcePrimitive_C1 (A B : ProjectiveChart) {g : V → ℂ} (hg : ContDiff ℝ 1 g)
    (hs : HasCompactSupport g) (ht : tsupport g ⊆ A.target) {y : V} (hy : y ∈ B.target) :
    ContDiffAt ℝ 1 (sourcePrimitive A B g) y :=
  sourcePrimitive_C1_of_sameChart A B hg hs ht (fun _ hx => sameChart_primitive_C1 A hg hs ht hx) hy

end
end OMA.FermatFourfold.Pham.KoppelmanOff
