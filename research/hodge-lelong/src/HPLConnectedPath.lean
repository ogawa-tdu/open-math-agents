import WLGeneral
import HMNormalOpen

/-! Chart segments connect any two points of the projective variety
by a compact connected trace of Hausdorff dimension at most one. -/
noncomputable section
namespace OMA.HodgeLelong
open OMA.S_wp_hodge_conjecture OMA.HodgeWeak OMA.HodgeCut OMA.HodgeFiniteness
open MeasureTheory Filter Set Metric
open scoped Topology
variable {n d : ℕ} {Y : Set (HSpace n)} {x y z : HSpace n}

def JoinedIn (Y : Set (HSpace n)) (x y : HSpace n) : Prop :=
  ∃ S : Set (HSpace n), IsCompact S ∧ IsConnected S ∧ S ⊆ Y ∧ dimH S ≤ 1 ∧ x ∈ S ∧ y ∈ S

theorem JoinedIn.refl (hx : x ∈ Y) : JoinedIn Y x x :=
  ⟨{x},isCompact_singleton,isConnected_singleton,singleton_subset_iff.mpr hx,
    by simp, rfl,rfl⟩

theorem JoinedIn.symm (h : JoinedIn Y x y) : JoinedIn Y y x := by
  obtain ⟨S,hc,hk,hs,hd,hx,hy⟩ := h
  exact ⟨S,hc,hk,hs,hd,hy,hx⟩

theorem JoinedIn.trans (h : JoinedIn Y x y) (k : JoinedIn Y y z) : JoinedIn Y x z := by
  obtain ⟨S,hc,hk,hs,hd,hx,hy⟩ := h
  obtain ⟨T,kc,kk,ks,kd,ky,kz⟩ := k
  exact ⟨S ∪ T,hc.union kc,IsConnected.union ⟨y,hy,ky⟩ hk kk,union_subset hs ks,
    by rw [dimH_union]; exact max_le hd kd,Or.inl hx,Or.inr kz⟩

theorem JoinedIn.chart {U : Set (HChartSpace d)} {g : HChartSpace d → Fin (n+1) → ℂ}
    (hg : HolLiftInto Y U g) {u v : HChartSpace d} {r : ℝ}
    (hs : ball u r ⊆ U) (hv : v ∈ ball u r) :
    JoinedIn Y (projPt (g u)) (projPt (g v)) := by
  let l (t : ℝ) := (1-t) • u + t • v
  let p (t : ℝ) := projPt (g (l t))
  have hl (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : l t ∈ U := by
    have hu : u ∈ ball u r := mem_ball_self (dist_nonneg.trans_lt (mem_ball.mp hv))
    exact hs ((convex_ball u r).segment_subset hu hv (by
      rw [segment_eq_image]
      exact ⟨t,ht,rfl⟩))
  have hp (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ContDiffAt ℝ 1 p t := by
    have sl : ContDiffAt ℝ 1 l t := by unfold l; fun_prop
    exact ((chart_smooth hg 1).contDiffAt (hg.1.mem_nhds (hl t ht))).comp t sl
  have hc : ContinuousOn p (Icc 0 1) := fun t ht => (hp t ht).continuousAt.continuousWithinAt
  refine ⟨p '' Icc (0 : ℝ) 1,isCompact_Icc.image_of_continuousOn hc,
    (isConnected_Icc (by norm_num : (0:ℝ) ≤ 1)).image p hc,?_,?_,
    ⟨0,by simp,by simp [p,l]⟩,⟨1,by simp,by simp [p,l]⟩⟩
  · rintro _ ⟨t,ht,rfl⟩
    exact (hg.2.2 _ (hl t ht)).2
  · refine le_trans (dimH_image_le_of_locally_lipschitzOn ?_)
      ((dimH_mono (subset_univ _)).trans (by simp [Real.dimH_univ_eq_finrank]))
    intro t ht
    obtain ⟨C,T,hT,h⟩ := (hp t ht).exists_lipschitzOnWith
    exact ⟨C,T,mem_nhdsWithin_of_mem_nhds hT,h⟩

theorem near_joined (hs : SmoothProj n d Y) (p : Y) :
    ∀ᶠ q : Y in 𝓝 p, JoinedIn Y p.val q.val := by
  obtain ⟨U,V,g,_,hg,_,hp,hcov,_,_,himm⟩ := hs.2.2 _ p.property
  obtain ⟨u,hu,hu'⟩ := (show p.val ∈ (fun t => projPt (g t)) '' U by
    rw [hcov]; exact ⟨p.property,hp⟩)
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp (hg.1.mem_nhds hu)
  have hrel := OMA.HodgeGreen.Normal.relative_open hs hg hu (himm _ hu)
    (Metric.ball_mem_nhds u hr)
  have c : Tendsto (Subtype.val : Y → HSpace n) (𝓝 p) (𝓝 (projPt (g u))) := by
    rw [show projPt (g u) = p.val from hu']
    exact continuous_subtype_val.continuousAt
  filter_upwards [c.eventually hrel] with q hq
  obtain ⟨v,hv,he⟩ := hq q.property
  rw [← hu',← he]
  exact JoinedIn.chart hg hsub hv

theorem joined_in (hs : SmoothProj n d Y) (hx : x ∈ Y) (hy : y ∈ Y) :
    JoinedIn Y x y := by
  let S := {p : Y | JoinedIn Y x p.val}
  have h : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro p hp
    filter_upwards [near_joined hs p] with q hq
    exact JoinedIn.trans hp hq
  have hc : IsOpen Sᶜ := by
    apply isOpen_iff_mem_nhds.mpr
    intro p hp
    filter_upwards [near_joined hs p] with q hq
    exact fun h => hp (JoinedIn.trans h hq.symm)
  let : ConnectedSpace Y := Subtype.connectedSpace hs.2.1
  have all : S = univ := IsClopen.eq_univ ⟨isOpen_compl_iff.mp hc,h⟩
    ⟨⟨x,hx⟩,JoinedIn.refl hx⟩
  exact (show (⟨y,hy⟩ : Y) ∈ S by rw [all]; exact mem_univ _)

end OMA.HodgeLelong
