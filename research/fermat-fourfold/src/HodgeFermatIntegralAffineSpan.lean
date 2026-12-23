import HodgeFermatIntegralAffineDetector
import HodgeFermatIntegralAffineRepresentatives
import HodgeFermatIntegralPhamPeriods
import HodgeFermatInfinityPresentation

/-! Integral generation of the rationalized affine group by the translated
Pham chambers. The ordered double detects each signed corner with unit weight. -/
namespace OMA.FermatFourfold
open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles OMA.IntegralSingular
open Pham Pham.Join
noncomputable section

namespace AffineSkeleton

/-- Every rationalization of an integral affine class has integral
coordinates in the basis of thirty-two smooth Pham translates. -/
theorem integral_affine_coefficients (x : (standardZ lastChart).homology 4) :
    ∃ a : Monomial → ℤ, ∑ j, a j • Infinity.affineCycleMap (Pi.single j 1) =
      integralToSupported lastChart x := by
  classical
  obtain ⟨v,hv⟩ := Infinity.affineCycleMap_bijective.2 (integralToSupported lastChart x)
  let w : BinaryLabel → ℚ := fun b => v (asTuple b)
  have hz := (integralToSupported_representative lastChart x).move fromChart
  rw [← hv,retract_affineCycleMap] at hz
  have hc := signedChamberEquiv_coordinates_integral w
    (integral_skeleton_coefficient (signedChamberEquiv w) hz)
  have hi (j : Monomial) : ∃ n : ℤ, v j = n := hc (Infinity.binaryOf j)
  choose a ha using hi
  have hab : ∑ j, (a j : ℚ) • (Pi.single j 1 : AffineModule) = v := by
    funext k
    simp [Finset.sum_apply,Pi.smul_apply,Pi.single_apply,ha]
  refine ⟨a,?_⟩
  rw [← hv,← hab,map_sum]
  simp only [Int.cast_smul_eq_zsmul,map_zsmul]

private theorem rationalize_affine_sum (a : Monomial → ℤ) :
    integralToSupported lastChart (∑ j, a j • integralAffineTranslatedClass j) =
      ∑ j, a j • Infinity.affineCycleMap (Pi.single j 1) := by
  simp only [map_sum,map_zsmul,integralToSupported_affineTranslated]

private theorem integralAffinePham_independent : LinearIndependent ℤ integralAffineTranslatedClass := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro a ha j
  have he := congrArg (integralToSupported lastChart) ha
  rw [rationalize_affine_sum,map_zero] at he
  have hv : Infinity.affineCycleMap (∑ i, a i • (Pi.single i 1 : AffineModule)) =
      Infinity.affineCycleMap 0 := by
    simpa only [map_sum,map_zsmul,map_zero] using he
  have hj := congrFun (Infinity.affineCycleMap_bijective.1 hv) j
  simpa [Finset.sum_apply,Pi.smul_apply,Pi.single_apply] using hj

/-- The thirty-two actual integral translated chamber classes are a basis
of the affine fourth singular homology over the integers. -/
def integralAffinePhamBasis : Module.Basis Monomial ℤ ((standardZ lastChart).homology 4) :=
  Module.Basis.mk integralAffinePham_independent (by
    intro x _
    obtain ⟨a,ha⟩ := integral_affine_coefficients x
    have h := integralToSupported_affine_injective ((rationalize_affine_sum a).trans ha)
    rw [← h]
    apply Submodule.sum_mem
    intro j _
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,rfl⟩))

theorem integralAffinePhamBasis_apply (j : Monomial) :
    integralAffinePhamBasis j = integralAffineTranslatedClass j :=
  Module.Basis.mk_apply _ _ _

end AffineSkeleton

namespace Pham

/-- An integral class from the affine chart lands in the integral Pham
span inside the official rational homology of the compact cubic. -/
theorem integral_affine_image_in_pham (x : (standardZ lastChart).homology 4) :
    includeFourHomology Infinity.affineIncl (integralToSupported lastChart x) ∈ integralPhamSpan := by
  obtain ⟨a,ha⟩ := AffineSkeleton.integral_affine_coefficients x
  rw [← ha,map_sum]
  apply integralPhamSpan.sum_mem
  intro j _
  rw [map_zsmul,Infinity.affineCycleMap_compactify]
  rw [cycleMap_single]
  exact integralPhamSpan.smul_mem _ (translatedClass_mem_integralPhamSpan j)

end Pham
end
end OMA.FermatFourfold
