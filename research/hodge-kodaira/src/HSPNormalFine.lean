import HSPNormalAtlas
import HSPNormalBound
import HSPNormalJac

/-! Finite atlas with a uniform tolerance for the unitary frame and density. -/
noncomputable section
namespace OMA.HodgeKodaira.Pairing
open OMA.S_wp_hodge_conjecture OMA.FS OMA.FS.Projector OMA.HodgeLefschetz
open OMA.HodgeFiniteness OMA.HodgeGreen.FrameCalc
open Set Filter Metric
open scoped Topology Manifold
variable {n d : ℕ} {Y : Set (HSpace n)} {L : HolLine Y d} {p : Finset (Patch L)}
open Complex (I)
open OMA.HodgeGreen.DualFS OMA.HodgeGreen
variable {a b : Patch L} {u : HChartSpace d}
open scoped Matrix
variable {δ : ℝ}

def Fine (δ : ℝ) (a : Patch L) : Prop :=
  Centered a ∧ ∀ y ∈ a.K, ∃ E : Fin d → HChartSpace d,
    Frame E (fderiv ℝ a.point y) (a.point y) ∧ NearUnitary δ (columns E) ∧ |frameWeight E - 1| ≤ δ

theorem near_frame {E : Fin d → HChartSpace d → HChartSpace d}
    (h0 : (fun i => E i 0) = OMA.HodgeGreen.Normal.axes d)
    (hc : ∀ i, ContinuousAt (E i) 0) (hδ : 0 < δ) :
    ∀ᶠ y in 𝓝 (0 : HChartSpace d), NearUnitary δ (columns (fun i => E i y)) ∧
      |frameWeight (fun i => E i y) - 1| ≤ δ := by
  let A (y : HChartSpace d) := columns (fun i => E i y)
  have one : A 0 = 1 := by unfold A; rw [h0,columns_axes]
  have ac : ContinuousAt A 0 :=
    (show Continuous (fun F : Fin d → HChartSpace d => columns F) from
      continuous_matrix fun i j => continuous_apply_apply j i).continuousAt.comp
      (continuousAt_pi.mpr hc)
  refine Eventually.and ?_ ?_
  · change ∀ᶠ y in 𝓝 (0 : HChartSpace d), ∀ r l, ‖(A y * (A y)ᴴ - 1) r l‖ ≤ δ
    apply eventually_all.mpr
    intro r
    apply eventually_all.mpr
    intro l
    have k : Continuous (fun M : Matrix (Fin d) (Fin d) ℂ => ‖(M * Mᴴ - 1) r l‖) :=
      (((continuous_id.mul continuous_id.matrix_conjTranspose).sub
        continuous_const).matrix_elem r l).norm
    have ht : ‖(A 0 * (A 0)ᴴ - 1) r l‖ < δ := by simpa [one] using hδ
    exact ((k.continuousAt.comp ac).eventually (gt_mem_nhds ht)).mono fun _ hy => le_of_lt hy
  · have k : Continuous (fun M : Matrix (Fin d) (Fin d) ℂ => |Complex.normSq M.det - 1|) :=
      ((Complex.continuous_normSq.comp continuous_id.matrix_det).sub continuous_const).abs
    have ht : |Complex.normSq (A 0).det - 1| < δ := by simpa [one] using hδ
    exact ((k.continuousAt.comp ac).eventually (gt_mem_nhds ht)).mono fun _ hy => le_of_lt hy

theorem fine_at (hs : SmoothProj n d Y) (L : HolLine Y d) (x : HSpace n) (hx : x ∈ Y)
    (hδ : 0 < δ) : ∃ a : Patch L, x ∈ a.W ∧ Fine δ a ∧ Nonempty (Chart a) := by
  obtain ⟨a,h0,⟨hk,hw,fr,hd,E,e0,hn,he⟩,⟨C⟩⟩ := centered_at hs L x hx
  have ev := near_frame e0 (fun i => (hn.stationary i).continuousAt) hδ
  obtain ⟨r,hr,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((isOpen_interior.eventually_mem hk).and ev)
  let K := closedBall (0 : HChartSpace d) r
  have hsub : K ⊆ a.K := fun _ h => interior_subset (sub h).1
  have z : (0 : HChartSpace d) ∈ interior K :=
    mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds _ hr)
  have op := (show ContinuousOn C.inv a.W from fun y hy =>
    (C.smooth y hy 0).continuousAt.continuousWithinAt).isOpen_inter_preimage
      a.op (isOpen_interior (s := K))
  have cov : Y ∩ (a.W ∩ C.inv ⁻¹' interior K) ⊆ a.point '' K := by
    intro y hy
    exact ⟨C.inv y,interior_subset hy.2.2,(C.right y ⟨hy.1,hy.2.1⟩).2⟩
  let b : Patch L := ⟨a.i,a.k,a.U,a.g,a.hg,a.im,a.imm,K,isCompact_closedBall _ _,
    hsub.trans a.sub,a.W ∩ C.inv ⁻¹' interior K,op,cov⟩
  have hin := C.right _ ⟨a.belongs (a.sub (interior_subset hk)),hw⟩
  have rev : C.inv (a.point 0) = 0 := C.inj (interior_subset hin.1) (interior_subset hk) hin.2
  have hz : a.point 0 ∈ b.W := ⟨hw,show C.inv (a.point 0) ∈ interior K by rwa [rev]⟩
  exact ⟨b,h0 ▸ hz,⟨⟨z,hz,fr,hd,E,e0,hn,he⟩,fun y hy =>
    ⟨fun i => E i y,he _ (a.sub (hsub hy)),(sub hy).2⟩⟩,
    ⟨C.inv,fun y hy => C.smooth y hy.1,fun y hy => ⟨hy.2.2,(C.right _ ⟨hy.1,hy.2.1⟩).2⟩,
      C.inj.mono hsub⟩⟩

theorem fine_atlas (hs : SmoothProj n d Y) (L : HolLine Y d) (hδ : 0 < δ) :
    ∃ (p : Finset (Patch L)) (_T : L2Atlas p), (∀ i : ↥p, Fine δ i.val) ∧
      Nonempty (∀ i : ↥p, Chart i.val) := by
  classical
  let S := {a : Patch L // Fine δ a ∧ Nonempty (Chart a)}
  have cov : Y ⊆ ⋃ a : S, a.val.W := by
    intro x hx
    obtain ⟨a,ha,hc,hd⟩ := fine_at hs L x hx hδ
    exact mem_iUnion.mpr ⟨⟨a,hc,hd⟩,ha⟩
  obtain ⟨s,hs'⟩ := (compact_proj hs.1).elim_finite_subcover
    (fun a : S => a.val.W) (fun a => a.val.op) cov
  let p : Finset (Patch L) := s.image Subtype.val
  have dec : ∀ a ∈ p, Fine δ a ∧ Nonempty (Chart a) := by
    intro a ha
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp ha
    exact b.property
  let C (i : ↥p) : Chart i.val := Classical.choice (dec i.val i.property).2
  have hsub : Y ⊆ ⋃ i : ↥p, i.val.W := by
    intro x hx
    obtain ⟨a,ha⟩ := mem_iUnion.mp (hs' hx)
    obtain ⟨ha,hx⟩ := mem_iUnion.mp ha
    exact mem_iUnion.mpr ⟨⟨a.val,Finset.mem_image.mpr ⟨a,ha,rfl⟩⟩,hx⟩
  obtain ⟨ρ,hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓘(ℝ,HSpace n))
    (compact_proj hs.1).isClosed (fun i : ↥p => i.val.W) (fun i => i.val.op) hsub
  have wt : Nonempty (WeightedCover p) := by
    refine ⟨fun i => ρ i,?_,ρ.nonneg,?_,?_⟩
    · intro i j
      exact (ρ i).property.contDiff.of_le (by exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤))
    · exact fun i _ hx => hρ i hx.2
    · intro x hx
      simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one hx
  exact ⟨p,⟨Classical.choice wt,fun a ha => (C ⟨a,ha⟩).chart_decoded,
    fun a ha => (C ⟨a,ha⟩).chart_buffered⟩,fun i => (dec i.val i.property).1,⟨C⟩⟩

end OMA.HodgeKodaira.Pairing
