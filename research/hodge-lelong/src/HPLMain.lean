import HPLConeParam
import HPLConeImm
import HPLPuncture
import HPLChow
import HPLComplement
import HPLHomology

/-! A single isolated-point extension statement suffices to pass from
the analytic Lefschetz theorem to the smooth algebraic flag criterion. -/
noncomputable section
namespace OMA.HodgeLelong
open OMA.S_wp_hodge_conjecture OMA.HodgeLefschetz OMA.HodgeKodaira OMA.HodgePD
open OMA.HodgeFiniteness OMA.HodgeRank OMA.HodgeBlocks OMA.HodgeFourReduction OMA.HodgeFourCycles
open OMA.HodgeCut OMA.FS OMA.FS.Projector OMA.HodgeWeak OMA.HodgeStrict OMA.HodgeLocal
open OMA.PeriodReduction
open Set Filter
open scoped Topology
variable {n d : ℕ} {Y : Set (HSpace n)} {L : HolLine Y d} {a b : Co n 2}

theorem cone_smooth_away {e : ℕ} (ch : Charts Y e) : SmoothAway (affineCone Y) e := by
  intro z hz hn
  obtain ⟨U,g,W,r,hg,imm,ow,hw,nw,right,cr,left⟩ := cone_param ch hn (hz.resolve_left hn)
  let f : ℂ × HChartSpace e → HomVec n := fun t => t.1 • g t.2
  let T : Set (ℂ × HChartSpace e) := {0}ᶜ ×ˢ U
  let V := T ∩ f ⁻¹' W
  have ot : IsOpen T := isClosed_singleton.isOpen_compl.prod hg.1
  have df : DifferentiableOn ℂ f T := by
    intro t ht
    have dg := hg.2.1.differentiableAt (hg.1.mem_nhds ht.2)
    exact (differentiableAt_fst.smul (dg.comp t differentiableAt_snd)).differentiableWithinAt
  refine ⟨V,W,f,r,df.continuousOn.isOpen_inter_preimage ot ow,ow,hw,fun h => nw 0 h rfl,
    df.mono inter_subset_left,?_,?_,?_,?_⟩
  · rintro ⟨c,u⟩ ht
    exact cone_imm hg u ht.1.2 (imm _ ht.1.2) c ht.1.1
  · apply Subset.antisymm
    · rintro _ ⟨⟨c,u⟩,ht,rfl⟩
      refine ⟨Or.inr ?_,ht.2⟩
      change projPt (c • g u) ∈ Y
      rw [OMA.ProjectorCells.projector_scale c ht.1.1]
      exact (hg.2.2 _ ht.1.2).2
    · rintro y ⟨hy,hyW⟩
      obtain ⟨hc,hu,he⟩ := right y hyW (hy.resolve_left (nw _ hyW))
      exact ⟨r y,⟨⟨hc,hu⟩,show f (r y) ∈ W by rwa [show f (r y) = y from he]⟩,he⟩
  · exact cr.mono fun y hy => ⟨hy.2,hy.1.resolve_left (nw _ hy.2)⟩
  · exact fun p hp => left p.1 hp.1.1 p.2 hp.1.2 hp.2

theorem chow_of_isolated (ext : IsolatedExtension n) {Z : Set (HSpace n)}
    (hc : IsCompact Z) (hn : IsConnected Z) (ch : Charts Z 2) : ProjAlg n Z := by
  have h : AnalyticCone Z := ext (affineCone Z) (cone_closed hc)
    (cone_accumulation ch hn.nonempty) (cone_smooth_away ch)
  exact h.projective (chart_points ch)

theorem divisor11_of_isolated (hs : SmoothProj n 3 Y) (ext : IsolatedExtension n) :
    Divisor11 hs :=
  divisor11_of_surface_chow hs fun _ _ => chow_of_isolated ext

theorem fourfold_of_isolated (hs : SmoothProj n 4 Y) (ext : IsolatedExtension n) :
    AtDegree Y 4 2 ↔ Primitive22 hs :=
  middle_of_surface_chow hs fun _ _ => chow_of_isolated ext


end OMA.HodgeLelong
