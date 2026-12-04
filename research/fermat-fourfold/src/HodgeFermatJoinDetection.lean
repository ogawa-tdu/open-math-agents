import HodgeFermatJoinDoubleComparison
import Hatcher.Singular.DoubleSimplexFundamentalClass
import HodgeFermatJoinAffineClasses

/-! # Independence of the 32 affine Fermat chamber classes -/

namespace OMA.FermatFourfold.AffineSkeleton

open CategoryTheory CategoryTheory.Limits Hatcher.Simplex
open OMA.HodgeFourCycles OMA.SegreChains OMA.SingularComparison
open OMA.S_wp_hodge_conjecture OMA.FermatFourfold.Pham.Join

noncomputable section

theorem differenceClass_ne_zero : fourCycleClass _ differenceCycle ≠ 0 := by
  apply differenceClass_of_nonzero
  let _ := doubleSimplexFundamentalClass_isIso coeff 4
  have hi := (ModuleCat.mono_iff_injective (doubleSimplexFundamentalClass coeff 4)).mp inferInstance
  intro he
  apply one_ne_zero (α := ℚ)
  apply hi
  exact he.trans (map_zero _).symm

theorem skeletonClass_injective : Function.Injective skeletonClass :=
  skeletonClass_injective_of_difference differenceClass_ne_zero

/-- The original map defined by the 32 smooth affine Pham monomials is injective. -/
theorem affineCycleMap_injective : Function.Injective Pham.Infinity.affineCycleMap :=
  affineCycleMap_injective_of_difference differenceClass_ne_zero

theorem affineCycleMap_range_finrank :
    Module.finrank ℚ (LinearMap.range Pham.Infinity.affineCycleMap) = 32 := by
  rw [← (LinearEquiv.ofInjective _ affineCycleMap_injective).finrank_eq]
  simp [Pham.AffineModule, Pham.Monomial, Pham.Binary]

end
end OMA.FermatFourfold.AffineSkeleton
