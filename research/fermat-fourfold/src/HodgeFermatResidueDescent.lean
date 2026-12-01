import HodgeFermatPhamSurvival
import HodgeFermatPrimitiveHodge

/-! Smooth representatives and cochain descent in the official Fermat four-group. -/
namespace OMA.FermatFourfold.Pham

open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles
noncomputable section

/-- Every official rational four-class of the Fermat cubic has a smooth representative.
The 32 smooth Pham cycles account for the primitive component and a smooth plane
accounts for degree. -/
theorem exists_smooth_four_representative (x : FourHomology cubic) :
    ∃ c : fourCycles cubic, IsSmoothChain c.val ∧ fourCycleClass cubic c = x := by
  let M := ((smoothChains 5 4).comap (fourCycles cubic).subtype).map (fourCycleClass cubic)
  have hp : LinearMap.ker geometricDegree ≤ M := by
    rw [degree_kernel_eq_pham_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    exact ⟨translatedCycle j, translatedCycle_smooth j, rfl⟩
  let P := yangYuPlane (Fin.last 20)
  have hl : yangYuClass (Fin.last 20) ∈ M :=
    ⟨includeFourCycles P.carrier_subset_cubic P.smoothCycle, P.smoothCycle_isSmooth,
      congrArg (includeFourHomology P.carrier_subset_cubic) P.smoothCycle_class⟩
  have h := M.add_mem (hp (splitDegree x).2.property) (M.smul_mem (geometricDegree x) hl)
  change x - geometricDegree x • yangYuClass (Fin.last 20) +
    geometricDegree x • yangYuClass (Fin.last 20) ∈ M at h
  rw [sub_add_cancel] at h
  exact h

/-- Boundary compatibility characterizes a unique descended integral on the full
official homology, thanks to the existence of smooth representatives. -/
theorem unique_descent_iff (ω : AmbientForm (HSpace 5) 4) :
    (∃! L : FourHomology cubic →ₗ[ℚ] ℂ, ∀ c : fourCycles cubic, IsSmoothChain c.val →
      L (fourCycleClass cubic c) = period ω c.val) ↔ Eigenperiod.VanishesOnSmoothBoundaries cubic ω := by
  refine ⟨fun h => Eigenperiod.descends_iff.mp h.exists, ?_⟩
  intro h
  obtain ⟨L,hL⟩ := Eigenperiod.descends_iff.mpr h
  refine ⟨L,hL,?_⟩
  intro g hg
  apply LinearMap.ext
  intro x
  obtain ⟨c,hc,rfl⟩ := exists_smooth_four_representative x
  exact (hg c hc).trans (hL c hc).symm

/-- A choice of singular cocycle realizing a linear functional on the actual
homology.  Cochains here evaluate arbitrary supported continuous simplices. -/
theorem exists_cocycle_of_functional (L : FourHomology cubic →ₗ[ℚ] ℂ) :
    ∃ C : Chain 4 (HSpace 5) →ₗ[ℚ] ℂ,
      (∀ c : fourCycles cubic, C c.val = L (fourCycleClass cubic c)) ∧
      ∀ b : Chain 5 (HSpace 5), ChainIn cubic b → C (boundary 4 b) = 0 := by
  obtain ⟨C,hC⟩ := (L.comp (fourCycleClass cubic)).exists_extend
  have onCycles (c : fourCycles cubic) : C c.val = L (fourCycleClass cubic c) :=
    LinearMap.congr_fun hC c
  refine ⟨C,onCycles,?_⟩
  intro b hb
  let c := boundaryToFourCycles cubic ⟨b,hb⟩
  change C c.val = 0
  rw [onCycles, show fourCycleClass cubic c = 0 from
    (Submodule.Quotient.mk_eq_zero _).mpr ((mem_fourBoundaries c).mpr ⟨b,hb,rfl⟩),map_zero]

/-- There is an actual singular four-cocycle on the Fermat cubic whose evaluations
on all 32 explicit chains are their integrated tube values. -/
theorem exists_tube_cocycle (R : ℝ) (hr : 0 < R) (hs : R ≤ 1 / 2) :
    ∃ C : Chain 4 (HSpace 5) →ₗ[ℚ] ℂ,
      (∀ b : Chain 5 (HSpace 5), ChainIn cubic b → C (boundary 4 b) = 0) ∧
      ∀ j, C (translatedCycle j).val = tubePeriod R (translatedCycle j).val := by
  obtain ⟨L,hL⟩ := exists_homology_tube_values R hr hs
  obtain ⟨C,hC,hb⟩ := exists_cocycle_of_functional L
  exact ⟨C,hb,fun j => (hC _).trans (hL j)⟩

end
end OMA.FermatFourfold.Pham
