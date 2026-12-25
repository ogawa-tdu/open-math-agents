import HSPNormal

noncomputable section
namespace OMA.HodgeKodaira.Pairing
open OMA.S_wp_hodge_conjecture OMA.FS OMA.FS.Projector OMA.HodgeLefschetz
open OMA.HodgeFiniteness OMA.HodgeGreen.FrameCalc
open Set Filter Metric
open scoped Topology Manifold
variable {n d : ℕ} {Y : Set (HSpace n)} {L : HolLine Y d} {p : Finset (Patch L)}

theorem Chart.chart_decoded {a : Patch L} (C : Chart a) : Decoded a :=
  ⟨C.inv,fun y hy => C.smooth y hy 1,C.right⟩

theorem Chart.chart_buffered {a : Patch L} (C : Chart a) : Buffered a := by
  intro u hu hw
  have h := C.right _ ⟨a.belongs (a.sub hu),hw⟩
  exact C.inj (interior_subset h.1) hu h.2 ▸ h.1

/-- The finite L² atlas may be chosen to consist of normal patches, with
the coordinate inverses defined smoothly on their ambient windows. -/
theorem normal_atlas (hs : SmoothProj n d Y) (L : HolLine Y d) :
    ∃ (p : Finset (Patch L)) (_T : L2Atlas p), (∀ i : ↥p, Centered i.val) ∧
      Nonempty (∀ i : ↥p, Chart i.val) := by
  classical
  let S := {a : Patch L // Centered a ∧ Nonempty (Chart a)}
  have cov : Y ⊆ ⋃ a : S, a.val.W := by
    intro x hx
    obtain ⟨a,ha,hc,hd⟩ := centered_at hs L x hx
    exact mem_iUnion.mpr ⟨⟨a,hc,hd⟩,ha ▸ hc.2.1⟩
  obtain ⟨s,hs'⟩ := (compact_proj hs.1).elim_finite_subcover
    (fun a : S => a.val.W) (fun a => a.val.op) cov
  let p : Finset (Patch L) := s.image Subtype.val
  have dec : ∀ a ∈ p, Centered a ∧ Nonempty (Chart a) := by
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
