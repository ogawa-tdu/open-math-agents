import HPLHeight
import HPLQuotient
import HPLConnected

/-! The normalized height of a section has enough local descending
directions for paths. This also treats singular, non-reduced sections. -/
noncomputable section
namespace OMA.HodgeLelong
open OMA.S_wp_hodge_conjecture OMA.HodgeLefschetz OMA.HodgeKodaira OMA.HodgePD
open OMA.HodgeFiniteness OMA.HodgeRank OMA.HodgeBlocks OMA.HodgeFourReduction OMA.HodgeFourCycles
open OMA.HodgeCut OMA.FS OMA.FS.Projector OMA.HodgeWeak OMA.HodgeStrict OMA.HodgeLocal
open OMA.PeriodReduction
open Set Filter
open scoped Topology
variable {n d : ℕ} {Y : Set (HSpace n)} {L : HolLine Y d} {a b : Co n 2}

variable {m : ℕ} {t : Fin (m+1) → Section L} (s : Section L)

theorem section_move (hs : SmoothProj n d Y) (h : SpansJets t)
    {bnd : ℕ} (hd : bnd + 1 ≤ d) (x : HSpace n) (hx : x ∈ Y)
    (hp : 0 < sectionHeight s t x) :
    LocalMove bnd Y s.zeros (sectionHeight s t) x := by
  have hn : x ∉ s.zeros := mt (sectionHeight_zero s hs h x hx).mpr hp.not_ge
  obtain ⟨i,hi⟩ := L.cover x hx
  obtain ⟨T,op,eq⟩ := ambient_open (L.opened i)
  have op' := op.inter (zeros_compact hs s).isClosed.isOpen_compl
  obtain ⟨U,g,q,W,hg,sub,imm,ow,mw,sw,sq,mq,right⟩ :=
    chart_decoder hs op' x ⟨hx,(eq x hx).mpr hi,hn⟩
  let p := fun u => projPt (g u)
  have frame (u) (hu : u ∈ U) : p u ∈ L.U i :=
    (eq _ (hg.2.2 u hu).2).mp (sub u hu).1
  have ne (u) (hu : u ∈ U) : s.val i (p u) ≠ 0 :=
    mt (s.zeros_iff (hg.2.2 u hu).2 (frame u hu)).mpr (sub u hu).2
  let f : HChartSpace d → Fin (m+1) → ℂ := fun u j => (t j).val i (p u) / s.val i (p u)
  have df : DifferentiableOn ℂ f U := by
    intro u hu
    apply DifferentiableAt.differentiableWithinAt
    apply differentiableAt_pi.mpr
    intro j
    simp only [f,div_eq_mul_inv]
    exact ((t j).hol i hg u hu (frame u hu)).mul
      ((s.hol i hg u hu (frame u hu)).inv (ne u hu))
  have inj : Function.Injective (fderiv ℝ f (q x)) :=
    quotient_injective h s hg (mq mw) (imm _ (mq mw)) i (frame _ (mq mw)) (ne _ (mq mw))
  obtain ⟨D,hD,r,hr,hu,k,hk,hess⟩ := exists_strong_convexity 0 hg.1 df (mq mw) inj
  refine ascent_move ow hg.1 (disjoint_left.mpr fun _ hy => (sw hy).2) mw sq
    (chart_smooth hg) (fun _ h' => (hg.2.2 _ h').2) (fun y hy hy' => right y ⟨hy',hy⟩)
    (squared_smooth 0 hg.1 df) (fun _ _ => mass_nonneg _) ?_ D (hd.trans hD) hr hu hk hess
  intro u hu'
  simpa only [squared,sub_zero] using height_ratio s t (hg.2.2 _ hu').2
    (frame _ hu') (ne _ hu')

theorem section_connected (hs : SmoothProj n d Y) (hd : 2 ≤ d) (h : SpansJets t) :
    IsConnected s.zeros :=
  connected_of_moves hs (zeros_compact hs s).isClosed (fun _ hx => hx.1)
    (sectionHeight_continuous s hs h) (sectionHeight_zero s hs h) (section_move s hs h hd)


end OMA.HodgeLelong
