import HodgeSurfaceIndependence
import HodgePlaneCells
import HodgeProjectiveLineCycle

namespace OMA.SegreAssembly
open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles OMA.SegreGeometry
open OMA.SegreProducts OMA.SegreChains OMA.SegreTransport OMA.ProjectorCells
open OMA.ProjectiveLineCycle

/-- For the upper bound only surjectivity in degree four of a cellular comparison
is needed. Its images on individual cells need not already be identified. -/
theorem spanning_of_cellular_surjection
    (comparison : (productCellIndices 4 → ℚ) →ₗ[ℚ] FourHomology segreFourfold)
    (onto : Function.Surjective comparison)
    {φ : Simplex 2 (HSpace 2) → ℚ} (hφ : IsTwoCocycleOn projectorPlane φ)
    (c : fourCycles projectorPlane)
    (hcut : capFourHomology _ φ hφ (fourCycleClass _ c) =
      twoCycleClass _ (widenLine explicitLineCycle))
    (hdegree : normalizeTwo φ lineSimplex = 1) :
    Submodule.span ℚ (Set.range ![rowClass c,middleClass explicitLineCycle,columnClass c]) = ⊤ := by
  let : Module.Finite ℚ (FourHomology segreFourfold) := Module.Finite.of_surjective comparison onto
  apply three_surface_span_of_rank_le_three hφ c explicitLineCycle hcut ((explicitLineCycle_value φ).trans hdegree)
  rw [← adjacent_cellular_ranks.2.1]
  have hr := LinearMap.finrank_range_le comparison
  rw [LinearMap.range_eq_top.mpr onto] at hr
  simpa using hr

/-- From the indicated cellular surjectivity and the two single-factor
evaluations one obtains the support conclusion for every supported four-cycle. -/
theorem segre_support_from_cellular_surjection
    (comparison : (productCellIndices 4 → ℚ) →ₗ[ℚ] FourHomology segreFourfold)
    (onto : Function.Surjective comparison)
    {φ : Simplex 2 (HSpace 2) → ℚ} (hφ : IsTwoCocycleOn projectorPlane φ)
    (c : fourCycles projectorPlane)
    (hcut : capFourHomology _ φ hφ (fourCycleClass _ c) =
      twoCycleClass _ (widenLine explicitLineCycle))
    (hdegree : normalizeTwo φ lineSimplex = 1)
    (v : fourCycles segreFourfold) :
    SmallSupport 8 2 surfaceUnion ∧ surfaceUnion ⊆ segreFourfold ∧
    ∃ a : Chain 4 (HSpace 8), ChainIn surfaceUnion a ∧ IsCycle a ∧
      ∃ b : Chain 5 (HSpace 8), ChainIn segreFourfold b ∧ boundary 4 b = v.val - a := by
  refine ⟨surfaceUnion_smallSupport,surfaceUnion_subset,mem_supportedRepresentatives.mp ?_⟩
  apply (mem_supportedRepresentatives_iff_class_in_range surfaceUnion_subset v).mpr
  let U := LinearMap.range (includeFourHomology surfaceUnion_subset)
  have covered {A : Set (HSpace 8)} (hA : A ⊆ surfaceUnion) (hX : A ⊆ segreFourfold)
      (u : FourHomology A) : includeFourHomology hX u ∈ U := by
    obtain ⟨d,rfl⟩ := (fourBoundaries A).mkQ_surjective u
    exact ⟨fourCycleClass surfaceUnion (includeFourCycles hA d),rfl⟩
  have hi : Submodule.span ℚ (Set.range ![rowClass c,middleClass explicitLineCycle,columnClass c]) ≤ U := by
    apply Submodule.span_le.mpr
    rintro x ⟨i,rfl⟩
    fin_cases i
    · exact covered (fun _ h => Or.inl (Or.inl h)) _ _
    · exact covered (fun _ h => Or.inl (Or.inr h)) _ _
    · exact covered (fun _ h => Or.inr h) _ _
  rw [spanning_of_cellular_surjection comparison onto hφ c hcut hdegree] at hi
  exact hi (Submodule.mem_top)

end OMA.SegreAssembly
