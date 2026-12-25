import HSPChangeDomain

/-! Continuity on the active chart of the scalar and cotangent density.
Each summand vanishes on a neighbourhood of the complement of its overlap. -/
noncomputable section
namespace OMA.HodgeKodaira.Pairing
open OMA.S_wp_hodge_conjecture OMA.FS OMA.FS.Projector OMA.HodgeLefschetz OMA.HodgeFiniteness
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace ContDiff
variable {n d : ℕ} {Y : Set (HSpace n)} {L B : HolLine Y d} {p : Finset (Patch L)}
variable (P : WeightedCover p) (C : ∀ i : ↥p, Chart i.val) (i j : ↥p)
variable {u : HChartSpace d}

theorem coord_contDiff (h : u ∈ domain i j) (k : ℕ) : ContDiffAt ℝ k (coord C i j) u := by
  have hi : ContDiffAt ℝ k i.val.point u :=
    (chart_smooth i.val.hg k).contDiffAt
      (i.val.hg.1.mem_nhds (i.val.sub (interior_subset h.1)))
  exact ((C j).smooth _ h.2 k).comp u hi

theorem back_cont (ha : u ∈ Active P i) (h : u ∈ domain i j) (k : Fin d) :
    ContinuousAt (fun x => back C i j x k) u := by
  obtain ⟨hy,he⟩ := transport_mem C i j h
  have hb : coord C i j u ∈ domain j i :=
    ⟨hy,show j.val.point (coord C i j u) ∈ i.val.W by rw [he]; exact active_in_W P i ha⟩
  have cd := (coord_contDiff C j i hb 1).fderiv_right (m := 0) (by simp)
  exact (cd.clm_apply (contDiffAt_const (c := axis k))).continuousAt.comp
    (coord_contDiff C i j h 0).continuousAt

theorem ratio_zero_near (ha : u ∈ Active P i) (hn : u ∉ domain i j) :
    ratio P C i j =ᶠ[𝓝 u] fun _ => 0 := by
  have hU := i.val.sub (interior_subset ha.1)
  have hc := i.val.continuous.continuousAt (i.val.hg.1.mem_nhds hU)
  have ht : i.val.point u ∉ tsupport (P.ρ j) :=
    fun ht => hn ⟨ha.1,P.supp j ⟨i.val.belongs hU,ht⟩⟩
  filter_upwards [hc.eventually (notMem_tsupport_iff_eventuallyEq.mp ht)] with x hx
  simp [ratio,show P.ρ j (i.val.point x) = 0 from hx]

theorem ratio_cont (ha : u ∈ Active P i) : ContinuousAt (ratio P C i j) u := by
  by_cases h : u ∈ domain i j
  · have cd := (coord_contDiff C i j h 1).fderiv_right (m := 0) (by simp)
    have cj : ContinuousAt (jac C i j) u :=
      (ContinuousLinearMap.continuous_det.continuousAt.comp cd.continuousAt).abs
    have cp := i.val.continuous.continuousAt (i.val.hg.1.mem_nhds
      (i.val.sub (interior_subset h.1)))
    apply (cj.mul ((P.smooth j 0).continuous.continuousAt.comp cp)).congr
    filter_upwards [(open_overlap i j).eventually_mem h] with x hx
    simp [ratio,hx]
  · exact continuousAt_const.congr (ratio_zero_near P C i j ha h).symm

private theorem continuousAt_finsetSum {X K : Type*} [TopologicalSpace X]
    [AddCommMonoid K] [TopologicalSpace K] [ContinuousAdd K] {x : X}
    {ι : Type*} (s : Finset ι) {f : ι → X → K} (h : ∀ j ∈ s, ContinuousAt (f j) x) :
    ContinuousAt (fun y => ∑ j ∈ s, f j y) x :=
  tendsto_finsetSum s h

theorem vol_cont : ContinuousOn (vol P C i) (Active P i) := by
  intro x hx
  apply ContinuousAt.continuousWithinAt
  unfold vol
  apply continuousAt_finsetSum
  exact fun j _ => ratio_cont P C i j hx

theorem gram_cont (r l : Fin d) :
    ContinuousOn (fun x => gram P C i x r l) (Active P i) := by
  intro x hx
  apply ContinuousAt.continuousWithinAt
  unfold gram
  apply continuousAt_finsetSum
  intro j _
  by_cases h : x ∈ domain i j
  · apply (Complex.continuous_ofReal.continuousAt.comp (ratio_cont P C i j hx)).mul
    apply continuousAt_finsetSum
    intro k _
    have c := back_cont P C i j hx h k
    exact ((continuous_apply r).continuousAt.comp c).mul
      ((continuous_apply l).continuousAt.comp c).star
  · apply (continuousAt_const (y := (0:ℂ))).congr
    filter_upwards [ratio_zero_near P C i j hx h] with y hy
    simp [show ratio P C i j y = 0 from hy]

end OMA.HodgeKodaira.Pairing
