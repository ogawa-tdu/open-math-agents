import HSPBase
noncomputable section
namespace OMA.HodgeKodaira.Pairing
open OMA.S_wp_hodge_conjecture OMA.FS OMA.FS.Projector OMA.HodgeLefschetz OMA.HodgeFiniteness
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace ContDiff
variable {n d : ℕ} {Y : Set (HSpace n)} {L B : HolLine Y d} {p : Finset (Patch L)}
variable (P : WeightedCover p) (C : ∀ i : ↥p, Chart i.val) (i j : ↥p)

theorem open_overlap : IsOpen (domain i j) :=
  (i.val.continuous.mono (interior_subset.trans i.val.sub)).isOpen_inter_preimage
    isOpen_interior j.val.op

theorem transport_mem {u : HChartSpace d} (h : u ∈ domain i j) :
    coord C i j u ∈ interior j.val.K ∧ j.val.point (coord C i j u) = i.val.point u :=
  (C j).right _ ⟨i.val.belongs (i.val.sub (interior_subset h.1)), h.2⟩

theorem coord_differentiable {u : HChartSpace d} (h : u ∈ domain i j) :
    DifferentiableAt ℝ (coord C i j) u := by
  have hi : ContDiffAt ℝ 1 i.val.point u :=
    (chart_smooth i.val.hg 1).contDiffAt (i.val.hg.1.mem_nhds
      (i.val.sub (interior_subset h.1)))
  exact (((C j).smooth _ h.2 1).comp u hi).differentiableAt (by simp)

theorem transport_inj : InjOn (coord C i j) (domain i j) := by
  intro x hx y hy e
  apply (C i).inj (interior_subset hx.1) (interior_subset hy.1)
  exact (transport_mem C i j hx).2.symm.trans
    ((congrArg j.val.point e).trans (transport_mem C i j hy).2)

theorem active_in_W {u : HChartSpace d} (h : u ∈ Active P i) : i.val.point u ∈ i.val.W :=
  P.supp i ⟨i.val.belongs (i.val.sub (interior_subset h.1)),subset_closure
    (show i.val.point u ∈ Function.support (P.ρ i) from h.2.ne')⟩

theorem back_tangent {u : HChartSpace d} (ha : u ∈ Active P i) (h : u ∈ domain i j)
    (r : Fin d) :
    fderiv ℝ j.val.point (coord C i j u) (axis r) =
      fderiv ℝ i.val.point u (back C i j u r) := by
  obtain ⟨hy,he⟩ := transport_mem C i j h
  have hb : coord C i j u ∈ domain j i :=
    ⟨hy,show j.val.point (coord C i j u) ∈ i.val.W by rw [he]; exact active_in_W P i ha⟩
  have rev := transport_mem C j i hb
  have hinv := (C i).inj (interior_subset rev.1) (interior_subset h.1) (rev.2.trans he)
  have hloc : i.val.point ∘ coord C j i =ᶠ[𝓝 (coord C i j u)] j.val.point :=
    ((open_overlap j i).eventually_mem hb).mono fun _ hz => (transport_mem C j i hz).2
  have diff : DifferentiableAt ℝ i.val.point (coord C j i (coord C i j u)) := by
    rw [hinv]
    exact ((chart_smooth i.val.hg 1).contDiffAt
      (i.val.hg.1.mem_nhds (i.val.sub (interior_subset h.1)))).differentiableAt (by simp)
  have e := hloc.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ diff (coord_differentiable C j i hb), hinv] at e
  rw [← e]
  rfl

end OMA.HodgeKodaira.Pairing
