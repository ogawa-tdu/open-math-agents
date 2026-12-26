import HRSRegular
import HRSGlue

/-! Density lifts through a projection open at a dense set of points,
inside a truncation whose boundary is avoided over the base open set. -/
noncomputable section
namespace OMA.HodgeStein
open OMA.S_wp_hodge_conjecture OMA.HodgeLelong OMA.HodgeFiniteness OMA.FS.Projector
open Set Filter
open scoped Topology
variable {n : ℕ}

theorem dense_above {C : Set (HomVec n)} {r : ℝ} {P : HomVec n →L[ℂ] Base} {U G : Set Base}
    (reg : C ⊆ closure {z | z ∈ C ∧ 𝓝 (P z) ≤ Filter.map P (𝓝[C] z)})
    (ou : IsOpen U) (dg : Dense G) (miss : ∀ b ∈ U, b ∉ P '' Link C r)
    {z : HomVec n} (hz : z ∈ Trunc C r) (hb : P z ∈ U) :
    z ∈ closure {x | x ∈ Trunc C r ∧ P x ∈ U ∩ G} := by
  have hm : mass z < r := lt_of_le_of_ne hz.2 fun e => miss _ hb ⟨z,⟨hz.1,e⟩,rfl⟩
  apply mem_closure_iff.mpr
  intro V ov hv
  let W := V ∩ {x : HomVec n | mass x < r} ∩ P ⁻¹' U
  have ow : IsOpen W := (ov.inter (isOpen_lt mass_continuous continuous_const)).inter
    (ou.preimage P.continuous)
  obtain ⟨y,hy,_,ho⟩ := mem_closure_iff_nhds.mp (reg hz.1) W
    (ow.mem_nhds ⟨⟨hv,hm⟩,hb⟩)
  have hW : P '' (W ∩ C) ∈ 𝓝 (P y) :=
    ho (image_mem_map (inter_mem (mem_nhdsWithin_of_mem_nhds (ow.mem_nhds hy)) self_mem_nhdsWithin))
  obtain ⟨_,⟨x,⟨hx,hc⟩,rfl⟩,hg⟩ := mem_closure_iff_nhds.mp (dg (P y)) _ hW
  exact ⟨x,hx.1.1,⟨hc,(show mass x < r from hx.1.2).le⟩,hx.2,hg⟩

end OMA.HodgeStein
