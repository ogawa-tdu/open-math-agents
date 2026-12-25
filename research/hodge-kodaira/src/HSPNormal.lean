import HSPBase
import HMNormalChart

/-! Pass from holomorphic Fubini–Study normal coordinates to the compact
domains and smooth ambient inverses used by the line-bundle L² construction. -/
noncomputable section
namespace OMA.HodgeKodaira.Pairing
open OMA.S_wp_hodge_conjecture OMA.FS OMA.FS.Projector OMA.HodgeLefschetz
open OMA.HodgeFiniteness OMA.HodgeGreen.FrameCalc
open Set Filter Metric
open scoped Topology Manifold
variable {n d : ℕ} {Y : Set (HSpace n)} {L : HolLine Y d} {p : Finset (Patch L)}

/-- The origin lies over the chart window, the axes are unitary there,
and the first variation of the pulled-back Fubini–Study form vanishes.
The moving unitary frame has stationary coefficients at the origin. -/
def Centered (a : Patch L) : Prop :=
  0 ∈ interior a.K ∧ a.point 0 ∈ a.W ∧
  Frame (OMA.HodgeGreen.Normal.axes d) (fderiv ℝ a.point 0) (a.point 0) ∧
  (∀ v w, HasFDerivAt (fun y => (fubiniStudy n (a.point y)
    ![fderiv ℝ a.point y v, fderiv ℝ a.point y w]).re) (0 : HChartSpace d →L[ℝ] ℝ) 0) ∧
  ∃ E : Fin d → HChartSpace d → HChartSpace d,
    (fun i => E i 0) = OMA.HodgeGreen.Normal.axes d ∧ NormalAt a.g 0 E ∧
    ∀ y ∈ a.U, Frame (fun i => E i y) (fderiv ℝ a.point y) (a.point y)

theorem centered_at (hs : SmoothProj n d Y) (L : HolLine Y d) (x : HSpace n) (hx : x ∈ Y) :
    ∃ a : Patch L, a.point 0 = x ∧ Centered a ∧ Nonempty (Chart a) := by
  obtain ⟨i,hi⟩ := L.cover x hx
  obtain ⟨k,hk⟩ := (standard hs).cover x hx
  obtain ⟨V,hV,eq⟩ := isOpen_induced_iff.mp (L.opened i)
  have he {y : HSpace n} (hy : y ∈ Y) : y ∈ V ↔ y ∈ L.U i := by
    change (⟨y,hy⟩ : Y) ∈ Subtype.val ⁻¹' V ↔ (⟨y,hy⟩ : Y) ∈ Subtype.val ⁻¹' L.U i
    rw [eq]
  obtain ⟨U,g,W,q,E,hg,h0,hx0,hw,hxw,sq,_,left,right,imm,hfr,hder,hc,hn,hu⟩ :=
    OMA.HodgeGreen.normal_parametrization hs hx
  let f := fun t => projPt (g t)
  change f 0 = x at hx0
  have q0 : q x = 0 := hx0 ▸ left 0 h0
  let A := U ∩ f ⁻¹' (V ∩ chartOpen k)
  have op : IsOpen A :=
    (chart_smooth hg 0).continuousOn.isOpen_inter_preimage hg.1 (hV.inter (chartOpen_isOpen k))
  have za : 0 ∈ A := ⟨h0,show f 0 ∈ V ∩ chartOpen k from
    hx0.symm ▸ (show x ∈ V ∩ chartOpen k from ⟨(he hx).mpr hi,hk⟩)⟩
  have ha : HolLiftInto Y A g :=
    ⟨op,hg.2.1.mono inter_subset_left,fun u h => hg.2.2 u h.1⟩
  have im (u) (h : u ∈ A) : f u ∈ L.U i ∩ chartOpen k :=
    ⟨(he (ha.2.2 u h).2).mp h.2.1,h.2.2⟩
  obtain ⟨r,hr,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (op.mem_nhds za)
  let K := closedBall (0 : HChartSpace d) r
  have hk0 : (0 : HChartSpace d) ∈ interior K :=
    mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds _ hr)
  have opW := (sq 0).continuousOn.isOpen_inter_preimage hw (isOpen_interior (s := K))
  have cov : Y ∩ (W ∩ q ⁻¹' interior K) ⊆ f '' K :=
    fun y hy => ⟨q y,interior_subset hy.2.2,right y ⟨hy.1,hy.2.1⟩⟩
  let a : Patch L := ⟨i,k,A,g,ha,im,fun u h => imm u h.1,K,isCompact_closedBall _ _,sub,
    W ∩ q ⁻¹' interior K,opW,cov⟩
  have inv : LeftInvOn q f K := fun u h => left u (sub h).1
  have hxw' : x ∈ a.W := ⟨hxw,show q x ∈ interior K by rwa [q0]⟩
  have hf : Frame (OMA.HodgeGreen.Normal.axes d) (fderiv ℝ f 0) (f 0) := by
    rw [hx0]
    exact hfr
  refine ⟨a,hx0,⟨hk0,?_,hf,hder,E,hc,hn,fun y hy => hu y hy.1⟩,⟨q,?_,?_,inv.injOn⟩⟩
  · change f 0 ∈ a.W
    rwa [hx0]
  · exact fun y hy j => (sq j).contDiffAt (hw.mem_nhds hy.1)
  · exact fun y hy => ⟨hy.2.2,right y ⟨hy.1,hy.2.1⟩⟩

end OMA.HodgeKodaira.Pairing
