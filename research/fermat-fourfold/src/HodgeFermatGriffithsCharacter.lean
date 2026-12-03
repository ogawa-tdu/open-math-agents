import HodgeFermatResidueDiagonalAction
import HodgeFermatResidueTranslates
import HodgeFermatPureGriffiths

/-! The character of the actual Griffiths integral on the closed translated
Pham cycles, with the normalization and orientation of their projective tubes. -/
namespace OMA.FermatFourfold.Pham
open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles OMA.SegreChains
noncomputable section
set_option maxRecDepth 4096
attribute [local irreducible] GlobalResidue.mixed monomialValue

private theorem matrixAction_apply (j : Monomial) (p : HSpace 5) :
    matrixAction j p = translate j p := rfl

/-- The character of the mixed ambient representative already holds on
smooth chains before either closedness or homology is imposed. -/
theorem mixed_period_translate (j : Monomial) (c : Chain 4 (HSpace 5)) (hs : IsSmoothChain c) :
    period GlobalResidue.mixed (pushAlong (ambientTranslate j) 4 c) =
      monomialValue j * period GlobalResidue.mixed c := by
  rw [period_translate j _ c hs]
  refine period_of_character_on (X := Set.univ) GlobalResidue.mixed
    (linearPullback (matrixAction j) GlobalResidue.mixed) (monomialValue j) ?_ c hs
    (fun _ _ _ => Set.mem_univ _)
  intro p _ v
  simp only [linearPullback,ContinuousAlternatingMap.compContinuousLinearMap_apply,Function.comp_def,matrixAction_apply]
  exact GlobalResidue.mixed_translate j p v

theorem residue_translated_pham (j : Monomial) :
    mixedHomologyPeriod (translatedClass j).val = monomialValue j * mixedHomologyPeriod phamClass := by
  change mixedHomologyPeriod (fourCycleClass cubic (translatedCycle j)) = _
  rw [mixedHomologyPeriod_apply _ (translatedCycle_smooth j),mixedHomologyPeriod_apply cycle cycle_smooth,
    translatedCycle_val]
  exact mixed_period_translate j cycle.val cycle_smooth

/-- The pure projective test recovers each of the 32 oriented tube
integrals for every radius in the range of the normal-circle calculation. -/
theorem griffiths_translated_tube (j : Monomial) (r : ℝ) (hr : 0 < r) (hs : r ≤ 1/2) :
    period griffithsTest (translatedCycle j).val = tubePeriod r (translatedCycle j).val := by
  rw [← griffithsTest_spec.2.1 (translatedCycle j) (translatedCycle_smooth j)]
  change mixedHomologyPeriod (translatedClass j).val = _
  rw [residue_translated_pham,translated_tubePeriod r hr hs,(mixed_homology_tube r hr hs).1]

/-- On the first coordinate rotation the character is the chosen primitive
cube root itself. -/
theorem residue_rotate_pham :
    mixedHomologyPeriod (rotateFourHomology phamClass) = cubicRoot * mixedHomologyPeriod phamClass := by
  rw [rotate_phamClass,residue_translated_pham,show unitMonomial 0 = (1,0,0,0,0) from rfl,monomialValue_first]

end
end OMA.FermatFourfold.Pham
