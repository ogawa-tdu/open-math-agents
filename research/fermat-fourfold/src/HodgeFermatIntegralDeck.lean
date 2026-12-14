import HodgeFermatIntegralDeckSymmetry
import HodgeFermatIntegralFirstTrace

/-! The integral compactification kills the unnormalized diagonal norm on
the integral affine Pham basis and on every integral affine four-class. -/
namespace OMA.FermatFourfold.Pham.IntegralDeck
open OMA.HodgeFourCycles OMA.IntegralSingular AffineSkeleton
noncomputable section

/-- Change of coefficients sends the geometric integral norm of each Pham
generator to the corresponding column of the five-factor norm matrix. -/
theorem integralToSupported_raw (j : Monomial) :
    integralToSupported lastChart (integralAffinePhamBasis j + onAffine (integralAffinePhamBasis j) +
      onAffine (onAffine (integralAffinePhamBasis j))) =
      Infinity.affineCycleMap ((Pi.single j 1 : AffineModule) + (fiveFactors rotation).toLin' (Pi.single j 1) +
        (fiveFactors rotation).toLin' ((fiveFactors rotation).toLin' (Pi.single j 1))) := by
  simp only [map_add,onAffine_commutes,integralAffinePhamBasis_apply,
    integralToSupported_affineTranslated,Infinity.deck_affineCycleMap]

/-- Every diagonal norm of an integral affine four-class bounds after compactification. -/
theorem norm_compactify (a : (standardZ lastChart).homology 4) :
    compactifyIntegral (a + onAffine a + onAffine (onAffine a)) = 0 :=
  norm_compactify_of_first_trace integral_first_trace a

end
end OMA.FermatFourfold.Pham.IntegralDeck
