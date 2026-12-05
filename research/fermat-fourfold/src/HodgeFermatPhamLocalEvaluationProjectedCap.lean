import HodgeFermatPhamLocalEvaluationCaps
import HodgeFermatPhamLocalEvaluationChains

/-! The relative normal projection of the sixteen actual projective chambers. -/
namespace OMA.FermatFourfold.Pham.LocalEvaluation
open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles OMA.SegreProducts OMA.SegreSkeleton
open StandardPlane PlaneTransport
noncomputable section

private abbrev P := yangYuPlane 0
private abbrev away := cubic \ standard.carrier
private abbrev inc := (Set.sdiff_subset : projectionDomain ⊆ cubic)
private abbrev incAway := (Set.sdiff_subset : projectionDomain \ standard.carrier ⊆ projectionDomain)
private abbrev normalizedCycle := moveFourCycles (normalizeCubic P) (dsOrderedCycle false)

/-- The same upper cap in the relative Mathlib chain complex used by normal projection. -/
def upperNormalClass : H.obj normalPair := LocalChains.ofCycle incAway upperRelativeCycle

theorem restore_upperNormalClass : H.map restore upperNormalClass =
    IntersectionComparison.relativeClass (Set.sdiff_subset : away ⊆ cubic)
      (moveFourHomology (normalizeCubic P) (dsOrderedClass false)) := by
  let v : relCycles cubic away := ⟨upperChain,
    fun s hs t => (upperChain_supported s hs t).1,
    fun s hs t => ⟨(upper_boundary_supported s hs t).1.1,(upper_boundary_supported s hs t).2⟩⟩
  let c := toRelCycles cubic away normalizedCycle
  have h : ChainIn away (v.val - c.val) := by
    change upperChain - normalizedCycle.val ∈ chainsIn away 4
    rw [← cap_decomposition,show upperChain - (upperChain + lowerChain) = -lowerChain by abel]
    exact (chainsIn away 4).neg_mem lowerChain_supported
  calc
    _ = LocalChains.ofCycle Set.sdiff_subset v :=
      LocalChains.ofCycle_inclusion incAway _ inc _ upperRelativeCycle v rfl
    _ = LocalChains.ofCycle Set.sdiff_subset c := LocalChains.ofCycle_eq_of_difference_away _ _ _ h
    _ = _ := LocalChains.ofCycle_absolute _ normalizedCycle

/-- Upper-cap normal projection gives the exact coefficient in the absolute intersection. -/
theorem project_upperNormalClass :
    H.map project upperNormalClass =
      (yangYuPlane 0).intersectionFunctional (dsOrderedClass false) • vertexGenerator :=
  (intersection_eq_iff_project P (dsOrderedClass false) _ upperNormalClass restore_upperNormalClass).mp rfl

theorem ds_first_intersection_iff_upper :
    (yangYuPlane 0).intersectionFunctional (dsOrderedClass false) = 1 ↔
      H.map project upperNormalClass = vertexGenerator := by
  simpa using intersection_eq_iff_project P (dsOrderedClass false) 1 upperNormalClass restore_upperNormalClass

/-- Compare a concrete affine-chart calculation term by term with the projected
16 chambers, using any relative cycle with precisely that target chain. -/
theorem ds_first_intersection_iff_projected_chain
    (p : relCycles OMA.SegreGeometry.projectorPlane PlaneLocalClass.punctured)
    (hp : p.val = moveChain normalProjection 4 upperChain) :
    (yangYuPlane 0).intersectionFunctional (dsOrderedClass false) = 1 ↔
      LocalChains.ofCycle Set.sdiff_subset p = vertexGenerator := by
  rw [ds_first_intersection_iff_upper]
  exact (congrArg (· = vertexGenerator)
    (LocalChains.ofCycle_natural incAway Set.sdiff_subset project upperRelativeCycle p hp)).to_iff

end
end OMA.FermatFourfold.Pham.LocalEvaluation
