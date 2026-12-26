import HPLConnectedPath

/-! Connectedness of a zero set via the height descent. No smoothness
or neighborhood retraction of the zero set itself is required. -/

noncomputable section
namespace OMA.HodgeLelong
open OMA.S_wp_hodge_conjecture OMA.HodgeWeak OMA.HodgeCut OMA.HodgeFiniteness
open MeasureTheory Filter Set Metric
open scoped Topology
variable {n d : ℕ} {Y : Set (HSpace n)} {x y z : HSpace n}

variable {Z : Set (HSpace n)} {F : HSpace n → ℝ}

theorem connected_of_moves (hs : SmoothProj n d Y) (hz : IsClosed Z) (sub : Z ⊆ Y)
    (hc : ContinuousOn F Y) (h : ∀ x ∈ Y, F x ≤ 0 ↔ x ∈ Z)
    (hloc : ∀ x ∈ Y, 0 < F x → LocalMove 1 Y Z F x) : IsConnected Z := by
  have move {W : Set (HSpace n)} (ho : IsOpen W) (hw : Z ⊆ W)
      {S : Set (HSpace n)} (hS : IsCompact S) (s : S ⊆ Y) (hd : dimH S ≤ 1) :
      ∃ g, GoodMove Y Z g ∧ MapsTo g S W := by
    have hk := compact_proj hs.1
    obtain ⟨ε,hε,he⟩ := small_sublevel_subset hk F hc h
      (ho.preimage continuous_subtype_val) hw
    obtain ⟨g,hg,hg'⟩ := compress hk hc hloc hε S hS s (by simpa using hd)
    exact ⟨g,hg,fun y hy => he ε le_rfl ⟨hg.maps (s hy),(hg' y hy).le⟩⟩
  constructor
  · by_contra hn
    obtain ⟨x,hx⟩ := hs.2.1.nonempty
    obtain ⟨g,_,hg⟩ := move isOpen_empty (fun z hz => (hn ⟨z,hz⟩).elim)
      isCompact_singleton (singleton_subset_iff.mpr hx) (by simp)
    exact hg (mem_singleton x)
  · intro A B ha hb cov xa yb
    by_contra hn
    obtain ⟨x,hx,ha'⟩ := xa
    obtain ⟨y,hy,hb'⟩ := yb
    obtain ⟨U,V,hu,hv,su,sv,dis⟩ := normal_separation (hz.inter hb.isClosed_compl)
      (hz.inter ha.isClosed_compl)
      (disjoint_left.mpr (fun z h₁ h₂ => (cov h₁.1).elim h₂.2 h₁.2))
    have hcover : Z ⊆ U ∪ V := by
      intro z hz'
      by_cases hzb : z ∈ B
      · exact Or.inr (sv ⟨hz',fun hza => hn ⟨z,hz',hza,hzb⟩⟩)
      · exact Or.inl (su ⟨hz',hzb⟩)
    have hxu : x ∈ U := su ⟨hx,fun hxb => hn ⟨x,hx,ha',hxb⟩⟩
    have hyv : y ∈ V := sv ⟨hy,fun hya => hn ⟨y,hy,hya,hb'⟩⟩
    obtain ⟨S,hS,conn,sy,hd,xs,ys⟩ := joined_in hs (sub hx) (sub hy)
    obtain ⟨g,hg,hm⟩ := move (hu.union hv) hcover hS sy hd
    have hconn := conn.isPreconnected.image g hg.continuous.continuousOn
    obtain ⟨z,_,zu,zv⟩ := hconn U V hu hv hm.image_subset
      ⟨x,⟨x,xs,hg.fixes hx⟩,hxu⟩ ⟨y,⟨y,ys,hg.fixes hy⟩,hyv⟩
    exact disjoint_left.mp dis zu zv

theorem cut_connected_of_two_le (hs : SmoothProj n d Y) (hd : 2 ≤ d) (l : HyperplaneForm n) :
    IsConnected (sectionOf Y l) :=
  connected_of_moves hs (compact_proj (section_proj hs.1 l)).isClosed inter_subset_left
    (height_continuous hs.1 l 0) (height_cut hs.1 l 0) (height_local (bnd := 1) hs hd l 0)

theorem cut_connected (hs : SmoothProj n 2 Y) (l : HyperplaneForm n) :
    IsConnected (sectionOf Y l) :=
  cut_connected_of_two_le hs le_rfl l

end OMA.HodgeLelong
