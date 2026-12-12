import HodgeFermatKoppelmanOffRegular
import HodgeFermatKoppelmanSingularityBound

/-! Local integrability in the target variable of the actual Leray chart form.
It can be paired with any continuous coefficient compactly supported in the chart. -/
namespace OMA.FermatFourfold.Pham.KoppelmanOff
open ResidueCharts Martinelli KoppelmanLeray MeasureTheory Metric Filter Set
open scoped Topology
noncomputable section
set_option maxRecDepth 4096

theorem leray_target_test_integrableOn (A : ProjectiveChart) {x : V} (hx : x ∈ A.target)
    (b : Fin 3 → V) : LocallyIntegrableOn (fun y => lerayChartForm A A x y b) A.target := by
  let K (y : V) := lerayChartForm A A x y b
  let U := A.target \ {x}
  have hopen : IsOpen U := A.hol.1.sdiff isClosed_singleton
  have hcont : ContinuousOn K U := by
    intro y hy
    have hn : A.point x ≠ A.point y := fun h => hy.2 (by
      simpa only [mem_singleton_iff, A.coord_point] using congrArg A.coord h.symm)
    have h := (lerayChartForm_jointSmooth A A hx hy.1 hn).continuousAt
    have hp : ContinuousAt (fun z : V => (x,z)) y := continuousAt_const.prodMk continuousAt_id
    exact ((h.comp (f := fun z : V => (x,z)) hp).eval_const b).continuousWithinAt
  intro y hy
  by_cases he : y = x
  · subst y
    let u (y : V) (i : Fin 3) := star (fderiv ℝ A.lift y (b i))
    have hu (i : Fin 3) : DifferentiableAt ℝ (fun s => u s i) x := by
      have h := ((lift_smoothAt A hx 2).fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
      exact (h.clm_apply (differentiableAt_const (c := b i))).star
    obtain ⟨C,hC,hbound⟩ := kernel_target_bound A hx hu
    let c := -6 * residueFactor A x
    have hK (s : V) : K s = c * polarizedKernel A.pivot (A.lift x) (A.lift s) (star (A.lift s)) (u s) := rfl
    obtain ⟨r,hr,hrB⟩ := Metric.mem_nhds_iff.mp
      ((show ∀ᶠ s in 𝓝 x, s ∈ A.target from A.hol.1.mem_nhds hx).and
        (eventually_nhdsWithin_iff.mp hbound))
    let B := ball x r \ {x}
    have hm : MeasurableSet B := measurableSet_ball.diff (measurableSet_singleton x)
    have hin (s : V) (hs : s ∈ B) : s ∈ U := ⟨(hrB hs.1).1,hs.2⟩
    let major (v : V) : ℝ := (‖c‖ * C) * ‖v‖ ^ (-(7:ℝ))
    have hmajor : IntegrableOn major (ball 0 r) := by
      apply integrableOn_ball_of_norm_le_rpow (μ := volume) (C := ‖c‖ * C) (α := 7)
        (by rw [real_dimension]; decide) (by rw [real_dimension]; norm_num)
      · exact .of_forall fun v => (Real.norm_of_nonneg (by dsimp [major]; positivity)).le
      · exact (show Measurable major by dsimp [major]; fun_prop).aestronglyMeasurable
    have hi := (hmajor.integrable_indicator measurableSet_ball).comp_sub_right x
    have hIB : IntegrableOn K B := by
      apply hi.integrableOn.mono' ((hcont.mono hin).aestronglyMeasurable hm)
      filter_upwards [ae_restrict_mem hm] with s hs
      have hh : s-x ∈ ball 0 r := by simpa [mem_ball, dist_eq_norm] using hs.1
      rw [indicator_of_mem hh, hK, norm_mul]
      have hl := mul_le_mul_of_nonneg_left ((hrB hs.1).2 hs.2) (norm_nonneg c)
      simpa [major, Real.rpow_neg (norm_nonneg _), Real.rpow_ofNat, div_eq_mul_inv, mul_assoc] using hl
    have hae : B =ᵐ[volume] ball x r := by
      filter_upwards [volume.ae_ne x] with s hs
      apply propext
      change (s ∈ ball x r ∧ s ≠ x) ↔ s ∈ ball x r
      simp [hs]
    exact ⟨ball x r, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hr),
      (integrableOn_congr_set_ae hae).mp hIB⟩
  · have hym : y ∈ U := ⟨hy,he⟩
    have h := hcont.locallyIntegrableOn hopen.measurableSet y hym (μ := volume)
    rwa [hopen.nhdsWithin_eq hym, A.hol.1.nhdsWithin_eq hy] at *

theorem leray_target_test_integrable (A : ProjectiveChart) {x : V} (hx : x ∈ A.target)
    (b : Fin 3 → V) {g : V → ℂ} (hg : Continuous g) (hs : HasCompactSupport g)
    (ht : tsupport g ⊆ A.target) : Integrable (fun y => lerayChartForm A A x y b * g y) := by
  have h := (leray_target_test_integrableOn A hx b).integrableOn_compact_subset ht hs
  apply (integrableOn_iff_integrable_of_support_subset (s := tsupport g) ?_).mp
  · exact h.mul_continuousOn hg.continuousOn hs
  · exact (Function.support_mul_subset_right _ _).trans (subset_tsupport g)

end
end OMA.FermatFourfold.Pham.KoppelmanOff
