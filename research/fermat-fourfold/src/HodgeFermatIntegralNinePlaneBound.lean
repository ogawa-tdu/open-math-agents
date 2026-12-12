import HodgeFermatIntegralIncidenceBound
import HodgeFermatIntegralIntersection

/-! A uniform bound for plane coordinates of a rationalized integral class. -/
namespace OMA.FermatFourfold.Pham
open OMA.IntegralSingular
noncomputable section

/-- For a zero-period integral class, nine times its rationalization is the
rationalization of an explicit integer combination of the Yang–Yu planes. -/
theorem nine_rationalized_period_zero (x : (standardZ cubic).homology 4) (hx : integralGriffithsPeriod x = 0) :
    ∃ a : Fin 21 → ℤ, (9 : ℤ) • integralToOfficial x = integralToOfficial (∑ i, a i • integralYangYuClass i) :=
  nine_rationalized_in_plane_span x hx fun i => auxiliaryEvaluation_integral i x

end
end OMA.FermatFourfold.Pham
