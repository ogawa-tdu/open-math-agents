import HodgeIntegralSingular
import HodgeFermatInfinityAction

/-! Integral lifts of the 32 projective Pham translates. -/
namespace OMA.FermatFourfold.Pham
open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles OMA.SegreChains
open OMA.IntegralChains OMA.IntegralSingular
noncomputable section

/-- Change coefficients on singular homology, then identify intrinsic chains
with official chains supported in the carrier. -/
def integralToSupported {E : Type} [TopologicalSpace E] (X : Set E) :
    (standardZ X).homology 4 →ₗ[ℤ] FourHomology X :=
  ((fourHomologyOfHomeomorph (X := (Set.univ : Set X)) (Y := X) (Homeomorph.Set.univ X)).toLinearMap.restrictScalars ℤ).comp
    (ratClass.comp (integralHomologyEquiv X).symm.toIntLinearEquiv.toLinearMap)

variable {X : Set (HSpace 5)}

private def translatedChamber (h : lastChart ⊆ X) (j : Monomial) (s : Finset (Fin 5)) : Simplex 4 X :=
  ⟨fun t => ⟨(translateChart j ⟨chamber s t, chamber_mem_cubic s t, chamber_affine s t⟩).val,
    h (translateChart j ⟨chamber s t, chamber_mem_cubic s t, chamber_affine s t⟩).property⟩,
    ((ambientTranslate j).continuous.comp (chamber s).continuous).subtype_mk _⟩

/-- The signed chamber sum with integer coefficients in the actual cubic. -/
def integralTranslatedChain (h : lastChart ⊆ X) (j : Monomial) : ZChain 4 X :=
  ∑ s : Finset (Fin 5), Finsupp.single (translatedChamber h j s) ((-1 : ℤ)^s.card)

private abbrev univLift (X : Set (HSpace 5)) : C(X,(Set.univ : Set X)) :=
  ⟨(Homeomorph.Set.univ X).symm, (Homeomorph.Set.univ X).symm.continuous⟩

theorem rat_integralTranslatedChain (h : lastChart ⊆ X) (j : Monomial) :
    rat (integralTranslatedChain h j) =
      moveChain (univLift X) 4 (translatedCycle j).val := by
  rw [integralTranslatedChain,translatedCycle_val,chain,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [rat_single,pushAlong_single,moveChain_single_on _ _ (fun t =>
    h (translateChart j ⟨chamber s t,chamber_mem_cubic s t,chamber_affine s t⟩).property)]
  push_cast
  rfl

/-- The integral boundary vanishes before passing to homology. -/
theorem integralTranslatedChain_closed (h : lastChart ⊆ X) (j : Monomial) : zBoundary 3 (integralTranslatedChain h j) = 0 := by
  apply rat_injective 3
  have hX : ChainIn X (translatedCycle j).val := fun s hs t =>
    h ⟨(translatedCycle j).property.1 s hs t,translatedCycle_affine j s hs t⟩
  rw [rat_boundary,rat_integralTranslatedChain,← moveChain_boundary _ _ hX,
    (show boundary 3 (translatedCycle j).val = 0 from (translatedCycle j).property.2),map_zero,map_zero]

def integralCycleIn (h : lastChart ⊆ X) (j : Monomial) : cycles4 X :=
  ⟨integralTranslatedChain h j,integralTranslatedChain_closed h j⟩

/-- The translated chamber cycle as a genuine mathlib singular homology class. -/
def integralClassIn (h : lastChart ⊆ X) (j : Monomial) : (standardZ X).homology 4 :=
  integralHomologyEquiv X ((LinearMap.range (intBoundary4 X)).mkQ (integralCycleIn h j))

abbrev integralAffineTranslatedCycle := integralCycleIn (X := lastChart) (Set.Subset.rfl)
abbrev integralAffineTranslatedClass := integralClassIn (X := lastChart) (Set.Subset.rfl)
abbrev integralTranslatedClass := integralClassIn (X := cubic) Set.inter_subset_left
abbrev integralToOfficial := integralToSupported cubic

theorem integralToSupported_classIn (h : lastChart ⊆ X) (j : Monomial)
    (c : fourCycles X) (hc : c.val = (translatedCycle j).val) :
    integralToSupported X (integralClassIn h j) = fourCycleClass X c := by
  let e := fourHomologyOfHomeomorph (X := (Set.univ : Set X)) (Y := X) (Homeomorph.Set.univ X)
  change e (ratClass ((integralHomologyEquiv X).symm ((integralHomologyEquiv X) _))) = _
  rw [AddEquiv.symm_apply_apply,ratClass_mk]
  calc
    _ = e (e.symm (fourCycleClass X c)) := by
      apply congrArg e
      apply congrArg (fourCycleClass _)
      apply Subtype.ext
      change rat (integralTranslatedChain h j) = moveChain (univLift X) 4 c.val
      rw [hc,rat_integralTranslatedChain]
    _ = _ := e.apply_symm_apply _

theorem integralToOfficial_translated (j : Monomial) :
    integralToOfficial (integralTranslatedClass j) = (translatedClass j : FourHomology cubic) :=
  integralToSupported_classIn _ j (translatedCycle j) rfl

theorem integralToSupported_affineTranslated (j : Monomial) :
    integralToSupported lastChart (integralAffineTranslatedClass j) = Infinity.affineCycleMap (Pi.single j 1) := by
  classical
  simp only [Infinity.affineCycleMap,LinearMap.sum_apply,LinearMap.smulRight_apply,LinearMap.proj_apply,
    Pi.single_apply,ite_smul,one_smul,zero_smul,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  exact integralToSupported_classIn (X := lastChart) _ j _ rfl

/-- The original closed Pham cycle, with its chosen orientation. -/
def integralPhamClass : (standardZ cubic).homology 4 := integralTranslatedClass (0,0,0,0,0)

theorem integralToOfficial_pham :
    integralToOfficial integralPhamClass = fourCycleClass cubic cycle :=
  (integralToOfficial_translated _).trans translatedClass_zero

/-- The subgroup of official rational classes admitting an integral lift. -/
def integralImage : Submodule ℤ (FourHomology cubic) := LinearMap.range integralToOfficial

theorem translatedSpan_le_integralImage :
    Submodule.span ℤ (Set.range fun j => (translatedClass j : FourHomology cubic)) ≤ integralImage := by
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  exact ⟨integralTranslatedClass j,integralToOfficial_translated j⟩

end
end OMA.FermatFourfold.Pham
