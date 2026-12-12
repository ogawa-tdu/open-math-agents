import HodgeFermatJoinExcision
import HodgeFermatJoinContraction
import HodgeFermatIntegralCoproduct

/-! Integral singular homology of the affine Fermat cubic, computed by
excision at the 32 outer chamber barycentres of its deformation retract. -/
namespace OMA.FermatFourfold.AffineSkeleton
open CategoryTheory CategoryTheory.Limits Hatcher.Relative
open OMA.IntegralSingular OMA.IntegralChains
noncomputable section

/-- The affine chart has torsion-free integral fourth homology of rank 32. -/
def affineIntegralEquiv :
    (standardZ Pham.lastChart).homology 4 ≃+ ((Fin 5 → Fin 2) →₀ ℤ) := by
  let X := TopCat.of (skeleton 5)
  let P := deletedPair X punctures
  letI : ContractibleSpace P.snd := punctureComplement_contractible
  exact (Hatcher.Singular.homologyIsoOfHomotopyEquiv
    (Pham.lastChartEquiv.toHomotopyEquiv.trans (fibreHomotopyEquiv 5)) Zcoeff 4 ≪≫
    ((Hatcher.Reduced.homologyIsoOfPositiveDegree Zcoeff 4 (by decide)).app X).symm ≪≫
    contractibleSubspaceHomologyIso P Zcoeff 4 ≪≫ punctureRelativeIso Zcoeff ≪≫
    integerCoproductIso _).addCommGroupIsoToAddEquiv

theorem affine_integral_rank : Module.finrank ℤ ((standardZ Pham.lastChart).homology 4) = 32 := by
  rw [affineIntegralEquiv.toIntLinearEquiv.finrank_eq]
  simp

end
end OMA.FermatFourfold.AffineSkeleton
