import HodgeFermatInfinityExcision
import HodgeFermatJoinDetection
import HodgeFermatResidueTranslates
import HodgeFermatFourHomology

/-! # The Pham class survives projective compactification

The relation bound uses only injectivity on the affine fibre and the
degree-five relative deck action. On the span of the 32 compactified
classes it suffices for the computed tube values to be homology invariant.
-/
namespace OMA.FermatFourfold.Pham
open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles
noncomputable section

theorem projective_relations_le_norm : LinearMap.ker cycleMap ≤ normRelations :=
  Infinity.kernel_le_norm_of_relative_fixed AffineSkeleton.affineCycleMap_injective (Infinity.relative_deck_fixed 5)

private theorem character_compatible : LinearMap.ker cycleMap ≤ LinearMap.ker monomialCharacter := by
  intro x hx
  change character (normRelations.mkQ x) = 0
  rw [show normRelations.mkQ x = 0 from (Submodule.Quotient.mk_eq_zero _).mpr (projective_relations_le_norm hx),
    map_zero]

theorem phamClass_ne_zero : phamClass ≠ 0 := by
  obtain ⟨L,hL,_⟩ := exists_normalized_eigencharacter character_compatible
  intro h
  simp [h] at hL

/-- A rational-linear functional on the official projective homology recovers
all 32 explicitly integrated values. Its extension outside their span can
depend on a choice of vector-space complement. -/
theorem exists_homology_tube_values (R : ℝ) (hr : 0 < R) (hs : R ≤ 1/2) :
    ∃ L : FourHomology cubic →ₗ[ℚ] ℂ,
      ∀ j, L (translatedClass j).val = tubePeriod R (translatedCycle j).val := by
  obtain ⟨f,hf⟩ := exists_homology_character_iff.mpr character_compatible
  refine ⟨tubePeriod R cycle.val • f,fun j => ?_⟩
  have he := hf (Pi.single j 1)
  rw [cycleMap_single] at he
  change f (translatedClass j).val = character (normRelations.mkQ (Pi.single j 1)) at he
  rw [character_monomial] at he
  change tubePeriod R cycle.val * f (translatedClass j).val = _
  rw [he,translated_tubePeriod R hr hs,mul_comm]

/-- A rotation eigenfunctional normalized by the nonzero, geometrically
computed tube integral on the closed Pham cycle. -/
theorem exists_tube_normalized_eigenfunctional (R : ℝ) (hr : 0 < R) (hs : R ≤ 1/2) :
    ∃ L : FourHomology cubic →ₗ[ℚ] ℂ, L phamClass = tubePeriod R cycle.val ∧
      L phamClass ≠ 0 ∧ ∀ x, L (rotateFourHomology x) = cubicRoot * L x := by
  obtain ⟨f,hf,he⟩ := exists_normalized_eigencharacter character_compatible
  let a := tubePeriod R cycle.val
  refine ⟨a • f, by simp [hf,a], ?_, ?_⟩
  · simpa [hf,a] using (cycle_tubePeriod R hr hs).2
  · intro x
    change a * f (rotateFourHomology x) = cubicRoot * (a * f x)
    rw [he,mul_left_comm]

theorem pham_range_lower : 22 ≤ Module.finrank ℚ (LinearMap.range cycleMap) := by
  have hk := Submodule.finrank_mono projective_relations_le_norm
  rw [normRelations_finrank] at hk
  have hh := cycleMap.finrank_range_add_finrank_ker
  have hd : Module.finrank ℚ AffineModule = 32 := by simp [AffineModule,Monomial,Binary]
  omega

/-- The directly integrated tubes determine a unique functional on the primitive part. -/
theorem existsUnique_primitive_tube_values (R : ℝ) (hr : 0 < R) (hs : R ≤ 1/2) :
    ∃! L : LinearMap.ker geometricDegree →ₗ[ℚ] ℂ,
      ∀ j, L (translatedClass j) = tubePeriod R (translatedCycle j).val := by
  obtain ⟨f,hf⟩ := exists_homology_tube_values R hr hs
  refine ⟨f.comp (LinearMap.ker geometricDegree).subtype,hf,?_⟩
  intro g hg
  apply LinearMap.ext
  intro x
  obtain ⟨a,rfl⟩ := official_pham_presentation.1 x
  have he : g.comp cycleMap = (f.comp (LinearMap.ker geometricDegree).subtype).comp cycleMap := by
    classical
    apply (Pi.basisFun ℚ Monomial).ext
    intro j
    simp only [Pi.basisFun_apply,LinearMap.comp_apply,cycleMap_single,Submodule.subtype_apply,hg,hf]
  exact LinearMap.congr_fun he a

end
end OMA.FermatFourfold.Pham
