import HPLCartier
import HLFlatChart

/-! A full dimensional immersion in the given projective manifold
parametrizes a relatively open neighborhood. -/
noncomputable section
namespace OMA.HodgeLelong
open OMA.S_wp_hodge_conjecture OMA.HodgeLefschetz OMA.HodgeKodaira OMA.HodgePD
open OMA.HodgeFiniteness OMA.HodgeRank OMA.HodgeBlocks OMA.HodgeFourReduction OMA.HodgeFourCycles
open OMA.HodgeCut OMA.FS OMA.FS.Projector OMA.HodgeWeak OMA.HodgeStrict OMA.HodgeLocal
open OMA.PeriodReduction
open Set Filter
open scoped Topology
variable {n d : ℕ} {Y : Set (HSpace n)} {L : HolLine Y d} {a b : Co n 2}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem relative_inverse (hs : SmoothProj n d Y) {V : Set E} {f : E → HSpace n}
    {v : E} (hv : v ∈ V) (op : IsOpen V) (sm : ContDiffOn ℝ 1 f V) (hy : MapsTo f V Y)
    (inj : Function.Injective (fderiv ℝ f v))
    (dim : Module.finrank ℝ E = Module.finrank ℝ (HChartSpace d)) :
    ∃ (W : Set (HSpace n)) (r : HSpace n → E), IsOpen W ∧ f v ∈ W ∧
      ContinuousOn r W ∧ MapsTo r W V ∧ (∀ y ∈ Y ∩ W, f (r y) = y) ∧
      ∀ᶠ u in 𝓝 v, r (f u) = u := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨U,g,T,q,hg,hT,ht,hq,mq,eq⟩ := decoder (fun h => chart_smooth h) hs _ (hy hv)
  let p := fun t => projPt (g t)
  let F := q ∘ f
  have sf := sm.contDiffAt (op.mem_nhds hv)
  have sq : ContDiffAt ℝ 1 q (f v) := (hq 1).contDiffAt (hT.mem_nhds ht)
  have sF : ContDiffAt ℝ 1 F v := sq.comp v sf
  have near : ∀ᶠ u in 𝓝 v, f u ∈ T := sf.continuousAt.eventually (hT.mem_nhds ht)
  have en : p ∘ F =ᶠ[𝓝 v] f := by
    filter_upwards [op.mem_nhds hv,near] with u hu ht' using eq _ ⟨ht',hy hu⟩
  have dp : DifferentiableAt ℝ p (F v) :=
    ((chart_smooth hg 1).contDiffAt (hg.1.mem_nhds (mq ht))).differentiableAt (by simp)
  have df := sF.differentiableAt (by simp)
  have hF : Function.Injective (fderiv ℝ F v) := by
    intro a b e
    apply inj
    rw [← en.fderiv_eq,fderiv_comp v dp df]
    exact congrArg (fderiv ℝ p (F v)) e
  have bij : Function.Bijective (fderiv ℝ F v).toLinearMap :=
    ⟨hF,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp hF⟩
  let D := (LinearEquiv.ofBijective (fderiv ℝ F v).toLinearMap bij).toContinuousLinearEquiv
  have dF : HasFDerivAt F (D : E →L[ℝ] HChartSpace d) v := df.hasFDerivAt
  let e := sF.toOpenPartialHomeomorph F dF one_ne_zero
  have es : v ∈ e.source := sF.mem_toOpenPartialHomeomorph_source dF one_ne_zero
  have et : q (f v) ∈ e.target := e.map_source es
  let r := e.symm ∘ q
  have cr : ContinuousAt r (f v) := (e.continuousAt_symm et).comp sq.continuousAt
  have atv : r (f v) = v := e.left_inv es
  have ev : ∀ᶠ y in 𝓝 (f v), y ∈ T ∧ q y ∈ e.target ∧ r y ∈ V ∧ f (r y) ∈ T := by
    have tend : Tendsto r (𝓝 (f v)) (𝓝 v) := by
      have he := cr.tendsto
      rwa [atv] at he
    filter_upwards [hT.mem_nhds ht,sq.continuousAt.eventually (e.open_target.mem_nhds et),
      tend (op.mem_nhds hv),tend.eventually near] with y h₁ h₂ h₃ h₄ using ⟨h₁,h₂,h₃,h₄⟩
  obtain ⟨W,hw,ow,mw⟩ := mem_nhds_iff.mp ev
  refine ⟨W,r,ow,mw,?_,fun _ h => (hw h).2.2.1,?_,?_⟩
  · intro y hy'
    have cy := ((hq 0).continuousOn.continuousAt (hT.mem_nhds (hw hy').1))
    exact ((e.continuousAt_symm (hw hy').2.1).comp cy).continuousWithinAt
  · intro y h
    obtain ⟨ht',he,hv',hfy⟩ := hw h.2
    have a : q (f (r y)) = q y := e.right_inv he
    have b := eq _ ⟨hfy,hy hv'⟩
    rw [a] at b
    exact b.symm.trans (eq y ⟨ht',h.1⟩)
  · filter_upwards [e.open_source.mem_nhds es] with u hu using e.left_inv hu


end OMA.HodgeLelong
