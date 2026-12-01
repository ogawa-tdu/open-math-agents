import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! Compact sets with smooth local retractions have a single smooth
ambient map that retracts an open neighborhood. -/
namespace OMA.SmoothNeighborhood
open Set Filter Metric
open scoped Topology
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [HasContDiffBump E]

private theorem cut_off {X U : Set E} {x : E} (ho : IsOpen U) (hx : x ∈ U)
    (r : E → E) (hr : ∀ k : ℕ, ContDiffOn ℝ k r U) (hm : MapsTo r U X)
    (hf : EqOn r id (U ∩ X)) :
    ∃ f : E → E, (∀ k : ℕ, ContDiff ℝ k f) ∧ EqOn f id X ∧ x ∈ interior (f ⁻¹' X) := by
  obtain ⟨δ,hδ,hU⟩ := Metric.isOpen_iff.mp ho x hx
  let b : ContDiffBump x := ⟨δ/4,δ/2,by positivity,by linarith⟩
  let f := fun y : E => y + b y • (r y - y)
  have hsub : closedBall x b.rOut ⊆ U := (closedBall_subset_ball (show b.rOut < δ by dsimp [b]; linarith)).trans hU
  have he (y : E) (hy : y ∉ closedBall x b.rOut) : f y = y := by
    have h := b.zero_of_le_dist (le_of_not_ge hy)
    simp [f,h]
  refine ⟨f,fun k => contDiff_iff_contDiffAt.mpr (fun y => ?_),fun y hy => ?_,?_⟩
  · by_cases hy : y ∈ U
    · exact contDiffAt_id.add (b.contDiffAt.smul (((hr k y hy).contDiffAt (ho.mem_nhds hy)).sub contDiffAt_id))
    · have hn : y ∈ (closedBall x b.rOut)ᶜ := fun h => hy (hsub h)
      apply contDiffAt_id.congr_of_eventuallyEq
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hn] with z hz using he z hz
  · by_cases hu : y ∈ U
    · simp [f,hf ⟨hu,hy⟩]
    · exact he y fun h => hu (hsub h)
  · apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [b.eventuallyEq_one,ho.mem_nhds hx] with y hy hU'
    simpa [f,hy,add_sub_cancel] using hm hU'

/-- Composition preserves every neighborhood already mapped into the set.
Compactness makes finitely many such compositions sufficient. -/
theorem exists_global_map {X : Set E} (hc : IsCompact X)
    (hl : ∀ x ∈ X, ∃ U : Set E, IsOpen U ∧ x ∈ U ∧ ∃ r : E → E,
      (∀ k : ℕ, ContDiffOn ℝ k r U) ∧ MapsTo r U X ∧ EqOn r id (U ∩ X)) :
    ∃ f : E → E, (∀ k : ℕ, ContDiff ℝ k f) ∧ EqOn f id X ∧ X ⊆ interior (f ⁻¹' X) := by
  classical
  have localMap (x : X) : ∃ f : E → E, (∀ k : ℕ, ContDiff ℝ k f) ∧
      EqOn f id X ∧ x.val ∈ interior (f ⁻¹' X) := by
    obtain ⟨U,ho,hx,r,hr,hm,hf⟩ := hl x x.property
    exact cut_off ho hx r hr hm hf
  choose g hg hfix hgood using localMap
  let V := fun x : X => interior ((g x) ⁻¹' X)
  obtain ⟨t,ht⟩ := hc.elim_finite_subcover V (fun _ => isOpen_interior)
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hgood _⟩)
  have finiteStep (s : Finset X) : ∃ f : E → E, (∀ k : ℕ, ContDiff ℝ k f) ∧
      EqOn f id X ∧ ∀ x ∈ X, (∃ a ∈ s, x ∈ V a) → x ∈ interior (f ⁻¹' X) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨id,fun _ => contDiff_id,fun _ _ => rfl,by simp⟩
    | @insert a s _ ih =>
      obtain ⟨f,hs,hF,hG⟩ := ih
      refine ⟨g a ∘ f,fun k => (hg a k).comp (hs k),fun x hx => ?_,?_⟩
      · simp only [Function.comp_apply,hF hx,id_eq,hfix a hx]
      · rintro x hx ⟨j,hj,hv⟩
        rcases Finset.mem_insert.mp hj with rfl | hj
        · have hn := (hs 1).continuous.continuousAt.preimage_mem_nhds
              (isOpen_interior.mem_nhds (show f x ∈ V j by rw [hF hx]; exact hv))
          exact mem_interior_iff_mem_nhds.mpr (mem_of_superset hn fun y hy =>
            (interior_subset : interior (g j ⁻¹' X) ⊆ g j ⁻¹' X) hy)
        · have hn := mem_interior_iff_mem_nhds.mp (hG x hx ⟨j,hj,hv⟩)
          apply mem_interior_iff_mem_nhds.mpr
          filter_upwards [hn] with y hy
          change g a (f y) ∈ X
          rwa [hfix a hy]
  obtain ⟨f,hs,hF,hG⟩ := finiteStep t
  refine ⟨f,hs,hF,fun x hx => hG x hx ?_⟩
  simpa only [mem_iUnion,exists_prop] using ht hx

end
end OMA.SmoothNeighborhood
