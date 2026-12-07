import HodgeFermatPlaneFunctionalSupport
import HodgeFermatPhamSecondSwapNormal

/-! The coordinate exchange preserving the second Yang–Yu plane preserves
its oriented intersection functional on the full fourth homology. -/
namespace OMA.FermatFourfold.Pham.SecondSwap
open OMA.HodgeFourCycles PlaneTransport StandardPlane
noncomputable section

theorem intersection_invariant (x : FourHomology cubic) :
    (yangYuPlane 1).intersectionFunctional (moveFourHomology onCubic x) =
      (yangYuPlane 1).intersectionFunctional x := by
  change intersection (moveFourHomology (normalizeCubic (yangYuPlane 1))
      (moveFourHomology onCubic x)) = intersection (moveFourHomology (normalizeCubic (yangYuPlane 1)) x)
  rw [moveFourHomology_comp,normalize_swap,← moveFourHomology_comp]
  exact LinearMap.congr_fun (normalPair.intersectionFunctional_eq_standard_of_carrier normalPair_carrier) _

end
end OMA.FermatFourfold.Pham.SecondSwap
