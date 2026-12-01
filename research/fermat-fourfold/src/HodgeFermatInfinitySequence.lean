import HodgeFermatInfinityAction

/-! The degree-five connecting map in the singular homology sequence of
the compactification. Naturality compares the actual deck action on the
relative group with rotation on the affine Pham classes. -/
namespace OMA.FermatFourfold.Pham.Infinity

open AlgebraicTopology CategoryTheory Hatcher.Relative
open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles OMA.SingularComparison OMA.ProjectorCells
noncomputable section

abbrev affineIncl := (Set.inter_subset_left : lastChart ⊆ cubic)
abbrev compactificationPair := TopPair.ofSubsets (X := TopCat.of (HSpace 5)) affineIncl
abbrev relativeFive := (homologyFunctor coeff 5).obj compactificationPair

/-- The geometric boundary in the official fourth homology of the affine chart. -/
def infinityBoundary : relativeFive →ₗ[ℚ] FourHomology lastChart :=
  (supportedHomologyEquiv lastChart).symm.toLinearMap.comp (pairConnecting compactificationPair coeff 5 4 rfl).hom

private theorem abstract_boundary (z : relativeFive) : supportedHomologyEquiv lastChart (infinityBoundary z) =
    pairConnecting compactificationPair coeff 5 4 rfl z :=
  (supportedHomologyEquiv lastChart).apply_symm_apply _

theorem infinityBoundary_exact :
    LinearMap.range infinityBoundary = LinearMap.ker (includeFourHomology affineIncl) := by
  let S := pairSequence compactificationPair coeff 5 4 rfl
  have ex := pairSequence_exact compactificationPair coeff 5 4 rfl
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    apply LinearMap.mem_ker.mpr
    apply (supportedHomologyEquiv cubic).injective
    rw [supportedHomologyEquiv_inclusion,map_zero]
    rw [abstract_boundary]
    exact ConcreteCategory.congr_hom ((S.sc ex.toIsComplex 2).zero) y
  · intro hx
    have hz := congrArg (supportedHomologyEquiv cubic) (LinearMap.mem_ker.mp hx)
    rw [supportedHomologyEquiv_inclusion,map_zero] at hz
    obtain ⟨y,hy⟩ := (ShortComplex.moduleCat_exact_iff _).mp (ex.exact 2) (supportedHomologyEquiv lastChart x) hz
    refine ⟨y, (supportedHomologyEquiv lastChart).injective ?_⟩
    change (supportedHomologyEquiv lastChart) ((supportedHomologyEquiv lastChart).symm _) = _
    rw [LinearEquiv.apply_symm_apply]
    exact hy

def pairDeck : compactificationPair ⟶ compactificationPair :=
  TopPair.ofHom (TopCat.ofHom deck) (TopCat.ofHom (translateChart diagonal)) (by rfl)

theorem boundary_natural (z : relativeFive) :
    moveFourHomology (translateChart diagonal) (infinityBoundary z) =
      infinityBoundary (((homologyFunctor coeff 5).map pairDeck) z) := by
  apply (supportedHomologyEquiv lastChart).injective
  rw [supportedHomologyEquiv_natural]
  change (HomologicalComplex.homologyMap (rationalSingularMap (translateChart diagonal)) 4)
    (supportedHomologyEquiv lastChart (infinityBoundary z)) = _
  rw [abstract_boundary,abstract_boundary]
  exact ConcreteCategory.congr_hom (pairConnecting_naturality pairDeck coeff 5 4 rfl) z

theorem relativeClass_deck (x : FourHomology cubic) :
    IntersectionComparison.relativeClass affineIncl (moveFourHomology deck x) =
      ((homologyFunctor coeff 4).map pairDeck) (IntersectionComparison.relativeClass affineIncl x) := by
  let q := HomologicalComplex.homologyMap ((chainComplexFunctorπ coeff).app compactificationPair) 4
  change q (supportedHomologyEquiv cubic (moveFourHomology deck x)) =
    ((homologyFunctor coeff 4).map pairDeck) (q (supportedHomologyEquiv cubic x))
  rw [supportedHomologyEquiv_natural]
  let H := HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.down ℕ) 4
  have e := congrArg H.map ((chainComplexFunctorπ coeff).naturality pairDeck)
  simp only [Functor.map_comp] at e
  exact ConcreteCategory.congr_hom e (supportedHomologyEquiv cubic x)

/-- If rotation acts trivially on the relative four-group, the transfer
identity and exactness imply that every degree-zero class comes from the
affine chart. This argument does not require computing the relative rank. -/
theorem affineImage_eq_degreeKernel_of_transfer
    (relative_fixed : ∀ z : infinityHomology, ((homologyFunctor coeff 4).map pairDeck) z = z)
    (transfer : FourHomology (points 4) →ₗ[ℚ] FourHomology cubic)
    (trace_formula : ∀ x, transfer (moveFourHomology projection x) =
      x + moveFourHomology deck x + moveFourHomology deck (moveFourHomology deck x)) :
    LinearMap.range (includeFourHomology affineIncl) = LinearMap.ker geometricDegree := by
  apply le_antisymm affineImage_le_degreeKernel
  intro x hx
  apply (IntersectionComparison.relativeClass_zero_iff affineIncl x).mp
  have hp : moveFourHomology projection x = 0 := LinearMap.mem_ker.mp (projection_kernel.symm ▸ hx)
  have h := congrArg (IntersectionComparison.relativeClass affineIncl) (trace_formula x).symm
  simp only [hp,map_zero,map_add,relativeClass_deck,relative_fixed] at h
  have hz : (3:ℚ) • IntersectionComparison.relativeClass affineIncl x = 0 := by
    calc
      _ = _ + _ + _ := by module
      _ = 0 := h
  exact (smul_eq_zero.mp hz).resolve_left (by norm_num)

/-- Exactness identifies a vanishing Pham combination with an actual relative
boundary. If the relative deck action is trivial and the affine classes are
independent, this forces the coefficients into the ten-dimensional norm image. -/
theorem kernel_le_norm_of_relative_fixed
    (injective : Function.Injective affineCycleMap)
    (relative_fixed : ∀ z : relativeFive, ((homologyFunctor coeff 5).map pairDeck) z = z) :
    LinearMap.ker cycleMap ≤ normRelations := by
  intro v hv
  have hz : affineCycleMap v ∈ LinearMap.ker (includeFourHomology affineIncl) := by
    rw [LinearMap.mem_ker,affineCycleMap_compactify,LinearMap.mem_ker.mp hv]
    rfl
  obtain ⟨z,hz⟩ := infinityBoundary_exact.symm ▸ hz
  apply mem_norm_of_fixed
  apply injective
  rw [← deck_affineCycleMap,← hz,boundary_natural,relative_fixed]

/-- A verified reduction of the compactification step to a relative action
and the transfer of the explicit cyclic projection. -/
theorem cycleMap_kernel_of_transfer_and_relative_fixed
    (injective : Function.Injective affineCycleMap)
    (relative_fixed : ∀ z : relativeFive, ((homologyFunctor coeff 5).map pairDeck) z = z)
    (transfer : FourHomology (points 4) →ₗ[ℚ] FourHomology cubic)
    (trace_formula : ∀ x, transfer (moveFourHomology projection x) =
      x + moveFourHomology deck x + moveFourHomology deck (moveFourHomology deck x)) :
    LinearMap.ker cycleMap = normRelations :=
  le_antisymm (kernel_le_norm_of_relative_fixed injective relative_fixed)
    (kills_norm_of_transfer transfer trace_formula)

/-- The two consecutive relative groups in the pair sequence respectively
control coverage of the primitive group and the relations among the lifts. -/
theorem betti_of_compactification
    (basis : Function.Bijective affineCycleMap)
    (relative_four_fixed : ∀ z : infinityHomology, ((homologyFunctor coeff 4).map pairDeck) z = z)
    (relative_fixed : ∀ z : relativeFive, ((homologyFunctor coeff 5).map pairDeck) z = z)
    (transfer : FourHomology (points 4) →ₗ[ℚ] FourHomology cubic)
    (trace_formula : ∀ x, transfer (moveFourHomology projection x) =
      x + moveFourHomology deck x + moveFourHomology deck (moveFourHomology deck x)) :
    Function.Surjective cycleMap ∧ LinearMap.ker cycleMap = normRelations ∧
      FiniteDimensional ℚ (FourHomology cubic) ∧ Module.finrank ℚ (FourHomology cubic) = 23 := by
  have covers : Function.Surjective cycleMap := by
    intro x
    obtain ⟨a,ha⟩ : x.val ∈ LinearMap.range (includeFourHomology affineIncl) :=
      (affineImage_eq_degreeKernel_of_transfer relative_four_fixed transfer trace_formula).symm ▸ x.property
    obtain ⟨v,rfl⟩ := basis.2 a
    exact ⟨v,Subtype.ext ((affineCycleMap_compactify v).symm.trans ha)⟩
  have relations := cycleMap_kernel_of_transfer_and_relative_fixed basis.1 relative_fixed transfer trace_formula
  exact ⟨covers,relations,official_betti_of_cycleMap covers relations⟩

end
end OMA.FermatFourfold.Pham.Infinity
