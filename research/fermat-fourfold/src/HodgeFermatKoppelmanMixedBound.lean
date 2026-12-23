import HodgeFermatKoppelmanJointBound
import HodgeFermatKoppelmanIntegralForms
import HodgeFermatKoppelmanSourceOverlap
import HodgeFermatKoppelmanLocalOverlap
import Mathlib.MeasureTheory.Function.Jacobian

/-! Joint local integrability in arbitrary source and target charts. A
coordinate change in the source moves each point of the projective diagonal
into one chart. Its real Jacobian is positive throughout the overlap. -/
namespace OMA.FermatFourfold.Pham.KoppelmanOff
open ResidueCharts Martinelli MeasureTheory Metric Filter Set
open scoped Topology
noncomputable section
set_option maxRecDepth 4096

private theorem mixed_integrable_on_overlap (A B : ProjectiveChart) (v : Fin 3 → V)
    {P : Set (V × V)} (hP : IsCompact P)
    (hsub : P ⊆ (A.transition B).source ×ˢ B.target) :
    IntegrableOn (fun p : V × V => lerayChartForm A B p.1 p.2 v) P := by
  let T := A.transition B
  let f := Prod.map (fun z : V => T z) (id : V → V)
  let J (p : V × V) := (fderiv ℝ T p.1).prodMap (ContinuousLinearMap.id ℝ V)
  let d (p : V × V) := (fderiv ℂ T p.1).det
  have hf (p) (hp : p ∈ P) : HasFDerivAt f (J p) p :=
    HasFDerivAt.prodMap p ((A.transition_hol B (hsub hp).1).restrictScalars ℝ).hasFDerivAt
      (hasFDerivAt_id _)
  have hJ (p : V × V) : (J p).det = (fderiv ℝ T p.1).det := by
    change LinearMap.det ((fderiv ℝ T p.1).toLinearMap.prodMap (LinearMap.id : V →ₗ[ℝ] V)) = _
    simp [LinearMap.det_prodMap,ContinuousLinearMap.det]
  have hpos (p) (hp : p ∈ P) : 0 < (J p).det := by
    rw [hJ]; exact A.transition_det_pos B (hsub hp).1
  have hfcont : ContinuousOn f P := fun p hp => (hf p hp).continuousAt.continuousWithinAt
  have hQ : IsCompact (f '' P) := hP.image_of_continuousOn hfcont
  have hin : f '' P ⊆ B.target ×ˢ B.target := by
    rintro _ ⟨p,hp,rfl⟩
    exact ⟨(T.map_source (hsub hp).1).1,(hsub hp).2⟩
  have hI := (lerayChartForm_joint_locallyIntegrable B v).integrableOn_compact_subset hin hQ
  have hi : InjOn f P := by
    intro p hp q hq he
    have he' : (T p.1,p.2) = (T q.1,q.2) := he
    exact Prod.ext (T.injOn (hsub hp).1 (hsub hq).1 (Prod.mk.inj he').1) (Prod.mk.inj he').2
  have : (volume : Measure V).IsAddHaarMeasure := inferInstance
  have : ((volume : Measure V).prod (volume : Measure V)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure _ _
  have hj := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
    ((volume : Measure V).prod (volume : Measure V)) hP.measurableSet
    (fun p hp => (hf p hp).hasFDerivWithinAt) hi
    (fun p : V × V => lerayChartForm B B p.1 p.2 v)).mp hI
  have hdcont : ContinuousOn d P := by
    intro p hp
    have hs : ContinuousAt (fderiv ℂ T) p.1 := by
      let e := ContinuousLinearMap.restrictScalarsIsometry ℂ V V ℝ ℝ
      apply e.isometry.isEmbedding.isInducing.continuousAt_iff.mpr
      apply ((A.transition_smoothAt B 1 (hsub hp).1).fderiv_right (m := 0) (by decide)).continuousAt.congr_of_eventuallyEq
      filter_upwards [T.open_source.mem_nhds (hsub hp).1] with a ha
      exact ((A.transition_hol B ha).hasFDerivAt.restrictScalars ℝ).fderiv.symm
    exact (ContinuousLinearMap.continuous_det.continuousAt.comp
      (hs.comp continuous_fst.continuousAt)).continuousWithinAt
  let c (p : V × V) := (star (d p))⁻¹
  have hc : ContinuousOn c P := hdcont.star.inv₀
    (fun p hp => by simpa [d] using A.transition_det_ne B (hsub hp).1)
  apply (hj.mul_continuousOn hc hP).congr_fun _ hP.measurableSet
  intro p hp
  change |(J p).det| • (lerayChartForm B B (T p.1) p.2 v) * c p = lerayChartForm A B p.1 p.2 v
  rw [← lerayChartForm_source_overlap A B B (hsub hp).1 p.2, abs_of_pos (hpos p hp),
    hJ, A.transition_real_det B (hsub hp).1]
  change (‖d p‖^2 : ℝ) • (lerayChartForm B B (T p.1) p.2 v) * (star (d p))⁻¹ =
    d p * lerayChartForm B B (T p.1) p.2 v
  rw [Complex.real_smul, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
  have hne : star (d p) ≠ 0 := by simpa [d] using A.transition_det_ne B (hsub hp).1
  change (star (d p) * d p) * _ * (star (d p))⁻¹ = _
  field_simp

/-- The coefficient remains locally absolutely integrable around every pair
of chart points, even when the charts use different homogeneous pivots. -/
theorem lerayChartForm_mixed_locallyIntegrable (A B : ProjectiveChart) (v : Fin 3 → V) :
    LocallyIntegrableOn (fun p : V × V => lerayChartForm A B p.1 p.2 v) (A.target ×ˢ B.target) := by
  let D := A.target ×ˢ B.target
  let K (p : V × V) := lerayChartForm A B p.1 p.2 v
  let U := D ∩ {p : V × V | A.point p.1 ≠ B.point p.2}
  have hD : IsOpen D := A.hol.1.prod B.hol.1
  have hU : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    intro p hp
    have hA := ((A.point_smoothOn 1).continuousOn.continuousAt (A.hol.1.mem_nhds hp.1.1)).comp
      (continuous_fst.continuousAt (x := p))
    have hB := ((B.point_smoothOn 1).continuousOn.continuousAt (B.hol.1.mem_nhds hp.1.2)).comp
      (continuous_snd.continuousAt (x := p))
    exact inter_mem (hD.mem_nhds hp.1) ((hA.prodMk hB)
      ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds hp.2))
  have hcont : ContinuousOn K U := fun p hp =>
    ((lerayChartForm_jointSmooth A B hp.1.1 hp.1.2 hp.2).continuousAt.eval_const v).continuousWithinAt
  rintro ⟨x,y⟩ hxy
  by_cases he : A.point x = B.point y
  · have hx := (transition_of_point A B hxy.1 hxy.2 he).1
    have hv := ((A.transition B).open_source.prod B.hol.1).mem_nhds
      (show (x,y) ∈ (A.transition B).source ×ˢ B.target from ⟨hx,hxy.2⟩)
    obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp hv
    have hc := mixed_integrable_on_overlap A B v (isCompact_closedBall (x,y) (r/2))
      ((closedBall_subset_ball (by linarith : r/2 < r)).trans hsub)
    exact ⟨_,mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds _ (half_pos hr)),hc⟩
  · have hmem : (x,y) ∈ U := ⟨hxy,he⟩
    have h := hcont.locallyIntegrableOn hU.measurableSet (x,y) hmem (μ := volume)
    change IntegrableAtFilter K (𝓝[D] (x,y)) volume
    rw [hU.nhdsWithin_eq hmem] at h
    rwa [hD.nhdsWithin_eq hxy]

end
end OMA.FermatFourfold.Pham.KoppelmanOff
