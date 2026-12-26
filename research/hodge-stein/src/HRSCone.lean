import HPLMain

/-! Normalize the punctured affine cone by the compact link of radius one.
All embeddings and norms here refer to the coordinates in the problem. -/
noncomputable section
namespace OMA.HodgeStein
open OMA.HodgeLelong
open OMA.S_wp_hodge_conjecture OMA.HodgeLefschetz OMA.HodgeKodaira OMA.HodgePD
open OMA.HodgeFiniteness OMA.HodgeRank OMA.HodgeBlocks OMA.HodgeFourReduction OMA.HodgeFourCycles
open OMA.HodgeCut OMA.FS OMA.FS.Projector OMA.HodgeWeak OMA.HodgeStrict OMA.HodgeLocal
open OMA.PeriodReduction
open Set Filter
open scoped Topology
variable {n d : ℕ} {Y : Set (HSpace n)} {L : HolLine Y d} {a b : Co n 2}

open Metric
variable {C : Set (HomVec n)}

/-- Stability under complex dilation, used only in the cone case. -/
def DilationStable (C : Set (HomVec n)) : Prop :=
  ∀ z ∈ C, ∀ a : ℂ, a ≠ 0 → a • z ∈ C

theorem affine_stable (Y : Set (HSpace n)) : DilationStable (affineCone Y) := by
  intro z hz a ha
  rcases hz with e | h
  · exact Or.inl (by rw [e,smul_zero])
  exact Or.inr (by rwa [OMA.ProjectorCells.projector_scale a ha])

theorem compact_link (hc : IsClosed C) (st : DilationStable C) :
    ∃ K : Set (↥(C \ {0})), IsCompact K ∧ ∀ x : ↥(C \ {0}), ∃ y ∈ K,
      ∃ a : ℂ, a ≠ 0 ∧ x.val = a • y.val := by
  let K : Set (↥(C \ {0})) := {x | ‖x.val‖ = 1}
  have image : Subtype.val '' K = C ∩ sphere 0 1 := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x.property.1,mem_sphere_zero_iff_norm.mpr hx⟩
    · rintro ⟨hz,h⟩
      have he := mem_sphere_zero_iff_norm.mp h
      have hn : z ≠ 0 := norm_ne_zero_iff.mp (he.symm ▸ one_ne_zero)
      exact ⟨⟨z,hz,hn⟩,he,rfl⟩
  refine ⟨K,?_,?_⟩
  · rw [Topology.IsEmbedding.subtypeVal.isCompact_iff,image]
    exact (isCompact_sphere (0 : HomVec n) 1).inter_left hc
  · intro x
    let r : ℂ := ‖x.val‖
    have h : x.val ≠ 0 := x.property.2
    have hr : r ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h)
    let y : ↥(C \ {0}) := ⟨r⁻¹ • x.val,st _ x.property.1 _ (inv_ne_zero hr),
      smul_ne_zero (inv_ne_zero hr) h⟩
    refine ⟨y,?_,r,hr,(smul_inv_smul₀ hr x.val).symm⟩
    change ‖r⁻¹ • x.val‖ = 1
    rw [norm_smul,norm_inv,show ‖r‖ = ‖x.val‖ by simp [r],inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

end OMA.HodgeStein
