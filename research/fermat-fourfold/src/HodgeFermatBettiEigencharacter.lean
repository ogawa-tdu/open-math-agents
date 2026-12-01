import HodgeFermatBettiRotations
import HodgeFermatEigenperiod

/-! # Descent of the algebraic Pham character to official homology

The chain-level three-term relation determines the value on the second
rotation once the first two values are specified. Extending to the full
space and projecting to the rotation character requires only that geometric
relations among the 32 translates annihilate the character.
-/

namespace OMA.FermatFourfold.Pham

open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles OMA.SegreChains

noncomputable section

private theorem translate_first_eq (x : HSpace 5) : translate (unitMonomial 0) x = rotateProjector x := by
  funext ij
  have hw (i : Fin 6) : unitWeight (unitMonomial 0) i = if i = 0 then cubicRoot else 1 := by
    fin_cases i <;> norm_num [unitWeight, unitMonomial, binaryExponent]
  change (unitWeight _ ij.1 * star (unitWeight _ ij.2)) * x ij =
    ((if ij.1 = 0 then cubicRoot else 1) * star (if ij.2 = 0 then cubicRoot else 1)) * x ij
  simp only [hw]

private theorem move_rotate (a : fourCycles cubic) :
    (moveFourCycles rotateCubic a).val = pushAlong (ambientTranslate (unitMonomial 0)) 4 a.val := by
  classical
  change moveChain rotateCubic 4 a.val = _
  have he : (∑ s ∈ a.val.support, Finsupp.single s (a.val s)) = a.val := Finsupp.sum_single _
  rw [← he, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro s hs
  rw [moveChain_single_on _ _ (a.property.1 s (Finsupp.mem_support_iff.mp hs)), pushAlong_single]
  congr 1
  ext t : 1
  exact (translate_first_eq _).symm

abbrev phamClass := fourCycleClass cubic cycle

theorem rotate_phamClass : rotateFourHomology phamClass = (translatedClass (unitMonomial 0)).val := by
  apply congrArg (fourCycleClass cubic)
  apply Subtype.ext
  rw [move_rotate, translatedCycle_val]
  rfl

theorem phamClass_rotation_relation :
    phamClass + rotateFourHomology phamClass + rotateFourHomology (rotateFourHomology phamClass) = 0 := by
  let a := moveFourCycles rotateCubic cycle
  have e : cycle + a + moveFourCycles rotateCubic a = 0 := by
    apply Subtype.ext
    change cycle.val + (moveFourCycles rotateCubic cycle).val + (moveFourCycles rotateCubic a).val = 0
    rw [move_rotate, move_rotate, show a.val = _ from move_rotate cycle]
    exact coordinateNorm_chain 0
  have eh := congrArg (fourCycleClass cubic) e
  rw [map_add, map_add, map_zero] at eh
  exact eh

/-- This rational character detects exactly one complex character of the five
coordinate actions in the tensor presentation. -/
def monomialCharacter : AffineModule →ₗ[ℚ] ℂ := character.comp normRelations.mkQ

/-- Exact criterion for all 32 Pham character evaluations to be realized on
the official homology. This does not require these translates to span. -/
theorem exists_homology_character_iff :
    (∃ L : FourHomology cubic →ₗ[ℚ] ℂ, ∀ x, L (cycleMap x).val = monomialCharacter x) ↔
      LinearMap.ker cycleMap ≤ LinearMap.ker monomialCharacter := by
  constructor
  · rintro ⟨L, hL⟩ x hx
    change cycleMap x = 0 at hx
    change monomialCharacter x = 0
    rw [← hL, hx, Submodule.coe_zero, map_zero]
  · intro hk
    let f := geometricDegree.ker.subtype.comp cycleMap
    have hf : LinearMap.ker f ≤ LinearMap.ker monomialCharacter := by
      intro x hx
      exact hk (show cycleMap x = 0 from Subtype.ext hx)
    let descended := (LinearMap.ker f).liftQ monomialCharacter hf
    let onRange := descended.comp f.quotKerEquivRange.symm.toLinearMap
    obtain ⟨L, hL⟩ := onRange.exists_extend
    refine ⟨L, fun x => ?_⟩
    have hh := LinearMap.congr_fun hL (f.quotKerEquivRange (f.ker.mkQ x))
    change L (f x) = descended (f.quotKerEquivRange.symm (f.quotKerEquivRange (f.ker.mkQ x))) at hh
    rw [LinearEquiv.symm_apply_apply] at hh
    exact hh

/-- Under the explicit boundary-compatibility test, the official homology has
a global eigenfunctional normalized to one on the actual smooth Pham cycle. -/
theorem exists_normalized_eigencharacter
    (hk : LinearMap.ker cycleMap ≤ LinearMap.ker monomialCharacter) :
    ∃ L : FourHomology cubic →ₗ[ℚ] ℂ, L phamClass = 1 ∧
      ∀ x, L (rotateFourHomology x) = cubicRoot * L x := by
  obtain ⟨P, hP⟩ := exists_homology_character_iff.mpr hk
  have h0 := hP (Pi.single (0,0,0,0,0) 1)
  rw [cycleMap_single, translatedClass_zero] at h0
  change P phamClass = character generator at h0
  rw [character_generator] at h0
  have h1 := hP (Pi.single (unitMonomial 0) 1)
  rw [cycleMap_single, ← rotate_phamClass] at h1
  change P (rotateFourHomology phamClass) = character (normRelations.mkQ _) at h1
  rw [character_monomial, show unitMonomial 0 = (1,0,0,0,0) from rfl, monomialValue_first] at h1
  have h2 := congrArg P phamClass_rotation_relation
  rw [map_add, map_add, h0, h1, map_zero] at h2
  refine ⟨Eigenperiod.project P, ?_, Eigenperiod.project_eigen P⟩
  apply (Eigenperiod.project_apply_of_orbit P phamClass ?_ ?_).trans h0
  · rw [h0, h1, mul_one]
  · rw [h1]
    linear_combination h2 - cubicRoot_character

end
end OMA.FermatFourfold.Pham
