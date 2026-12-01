import HodgeFermatResidueChamberIntegral
import HodgeSmoothStokesChain
import HodgeFermatResiduePeriod

/-! The global moving-normal residue has the computed tube period on the
official, closed rational Pham cycle. -/
namespace OMA.FermatFourfold.Pham.ResidueChart
open OMA.S_wp_hodge_conjecture OMA.SmoothStokes
noncomputable section

theorem mixed_period_eq_tube (R : ℝ) (hR : 0 < R) (hs : R ≤ 1/2) :
    period GlobalResidue.mixed cycle.val = tubePeriod R cycle.val := by
  let β := AffineTransgression.primitive AffineTransgression.hermitianTangent
  have hb (r : ℕ) : ContDiff ℝ r β := AffineTransgression.primitive_smooth _
    (AffineTransgression.hermitianTangent_smooth r)
  have hd : Continuous (extDeriv β) := (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ
    ChartVector ℂ).continuous.comp ((hb 2).continuous_fderiv (by norm_num))
  have he := period_of_affine_difference GlobalResidue.mixed (extDeriv β) hd
    (fun y v hy hv => by
      rw [mixed_pullback,eulerForm_apply]
      exact AffineTransgression.hermitian_mixed_eq_radial_add_exact y v hy hv)
  rw [he,integral_extDeriv_on_cycle β (hb 1) affineCycle.val affineCycle_smooth affineCycle_closed,
    add_zero,(cycle_tubePeriod R hR hs).1]

theorem mixed_period_ne_zero : period GlobalResidue.mixed cycle.val ≠ 0 := by
  rw [mixed_period_eq_tube (1/2) (by norm_num) le_rfl]
  exact (cycle_tubePeriod _ (by norm_num) le_rfl).2

end
end OMA.FermatFourfold.Pham.ResidueChart
