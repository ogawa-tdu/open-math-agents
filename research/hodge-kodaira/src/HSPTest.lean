import HSPBase

/-! Extending a chart-supported scalar test in a holomorphic frame.
The ambient decoder is used only on its smooth locus. -/
noncomputable section
namespace OMA.HodgeKodaira.Pairing
open OMA.S_wp_hodge_conjecture OMA.FS OMA.FS.Projector OMA.HodgeLefschetz OMA.HodgeFiniteness
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace ContDiff
variable {n d : ℕ} {Y : Set (HSpace n)} {L B : HolLine Y d} {p : Finset (Patch L)}
variable (P : WeightedCover p) (C : ∀ i : ↥p, Chart i.val) (i : ↥p) (F : Frames L B)

include C in
/-- The scalar test extends to all frames, with the same support bound on its
Dolbeault differential. Only the active part of the chart needs smoothness. -/
theorem lift_test {S : Set (HChartSpace d)} (hS : IsCompact S) (hsub : S ⊆ Active P i)
    (f : HChartSpace d → ℂ) (sm : ∀ u ∈ Active P i, ∀ k : ℕ, ContDiffAt ℝ k f u)
    (zero : ∀ u ∉ S, f u = 0) :
    ∃ t : SmoothSec B, (∀ u ∈ Active P i, t.val (F.idx i.val) (i.val.point u) = f u) ∧
      (∀ u ∈ Active P i, ∀ k, t.secDb (F.idx i.val) i.val.g u k = db k f u) ∧
      (∀ j : ↥p, ∀ u ∈ j.val.K, j.val.point u ∉ i.val.point '' S →
        t.val (F.idx j.val) (j.val.point u) = 0) ∧
      (∀ j : ↥p, ∀ u ∈ j.val.K, j.val.point u ∉ i.val.point '' S →
        ∀ k, t.secDb (F.idx j.val) j.val.g u k = 0) := by
  let a := i.val
  let e := F.idx a
  let E := a.point '' S
  have au (u) (hu : u ∈ Active P i) : u ∈ a.U := a.sub (interior_subset hu.1)
  have aw (u) (hu : u ∈ Active P i) : a.point u ∈ a.W :=
    P.supp i ⟨a.belongs (au u hu),subset_closure (show a.point u ∈ Function.support (P.ρ i)
      from hu.2.ne')⟩
  have inv (u) (hu : u ∈ Active P i) : (C i).inv (a.point u) = u := by
    have h := (C i).right _ ⟨a.belongs (au u hu), aw u hu⟩
    exact (C i).inj (interior_subset h.1) (interior_subset hu.1) h.2
  have hE : IsClosed E :=
    (hS.image_of_continuousOn (a.continuous.mono (fun u hu => au u (hsub hu)))).isClosed
  have he (x) (hx : x ∈ E) : x ∈ B.U e := by
    obtain ⟨u,hu,rfl⟩ := hx
    exact F.mem _ u (au u (hsub hu))
  let b := a.W.indicator (f ∘ (C i).inv)
  have bz (x) (hx : x ∈ Y) (hn : x ∉ E) : b x = 0 := by
    by_cases hw : x ∈ a.W
    · rw [show b x = _ from indicator_of_mem hw _,Function.comp_apply]
      exact zero _ (fun h => hn ⟨_,h,((C i).right x ⟨hx,hw⟩).2⟩)
    · exact indicator_of_notMem hw _
  let t : SmoothSec B := {
    val j y := b y * B.t j e y
    glue j k y hy hj hk := by
      by_cases h : y ∈ E
      · rw [mul_left_comm (B.t j k y),B.comp j k e y hy hj hk (he y h)]
      · rw [bz y hy h,zero_mul,zero_mul,mul_zero]
    sm j U g hg u hu hj r := by
      let q := fun z => projPt (g z)
      have hq : ContDiffAt ℝ r q u := (chart_smooth hg r).contDiffAt (hg.1.mem_nhds hu)
      by_cases h : q u ∈ E
      · have hje : projPt (g u) ∈ B.U j ∩ B.U e := ⟨hj,he _ h⟩
        have op : IsOpen (Subtype.val ⁻¹' (B.U j ∩ B.U e) : Set Y) :=
          (B.opened j).inter (B.opened e)
        have hw : q u ∈ a.W := by
          obtain ⟨v,hv,hv'⟩ := h
          exact hv' ▸ aw v (hsub hv)
        have hv : (C i).inv (q u) ∈ Active P i := by
          obtain ⟨v,hv,hv'⟩ := h
          rw [← hv',inv v (hsub hv)]
          exact hsub hv
        have hh : ContDiffAt ℝ r (fun z => b (q z)) u := by
          apply ((sm _ hv r).comp u (((C i).smooth _ hw r).comp u hq)).congr_of_eventuallyEq
          filter_upwards [hq.continuousAt.eventually (a.op.eventually_mem hw)] with z hz
          exact indicator_of_mem hz _
        exact hh.mul (smooth_of_hol op (B.hol j e) hg hu hje r)
      · apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
        filter_upwards [hq.continuousAt.eventually
          (hE.isOpen_compl.eventually_mem (show q u ∈ Eᶜ from h)),hg.1.eventually_mem hu] with z hz hu'
        exact mul_eq_zero_of_left (bz _ (hg.2.2 z hu').2 hz) _
  }
  have hval (u) (hu : u ∈ Active P i) : t.val (F.idx i.val) (i.val.point u) = f u := by
    have h := F.mem a u (au u hu)
    have hy := a.belongs (au u hu)
    have ht : B.t e e (a.point u) = 1 := by
      apply mul_left_cancel₀ (B.ne e e _ hy h h)
      rw [B.comp e e e _ hy h h h,mul_one]
    change b (a.point u) * B.t e e (a.point u) = f u
    rw [ht,mul_one]
    exact (indicator_of_mem (aw u hu) _).trans (congrArg f (inv u hu))
  refine ⟨t,hval,?_,?_,?_⟩
  · intro u hu k
    have h : (fun z => t.val (F.idx i.val) (i.val.point z)) =ᶠ[𝓝 u] f :=
      ((active_open P i).eventually_mem hu).mono hval
    change db k (fun z => t.val (F.idx i.val) (i.val.point z)) u = db k f u
    rw [db,db,h.fderiv_eq]
  · intro j u hu hn
    exact mul_eq_zero_of_left (bz _ (j.val.belongs (j.val.sub hu)) hn) _
  · intro j u hu hn k
    have h : (fun z => t.val (F.idx j.val) (j.val.point z)) =ᶠ[𝓝 u] fun _ => 0 := by
      have ne := j.val.hg.1.eventually_mem (j.val.sub hu)
      have hc := j.val.continuous.continuousAt (j.val.hg.1.mem_nhds (j.val.sub hu))
      filter_upwards [ne,hc.eventually (hE.isOpen_compl.eventually_mem hn)] with z hz hz'
      exact mul_eq_zero_of_left (bz _ (j.val.belongs hz) hz') _
    change db k (fun z => t.val (F.idx j.val) (j.val.point z)) u = 0
    rw [db,h.fderiv_eq]
    simp

end OMA.HodgeKodaira.Pairing
