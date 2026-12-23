import HodgeFermatResidueChamberPeriod
import HodgeFermatResidueComparisonCorrectionPeriod
import HodgeFermatGlobalResidueClosed
import HodgeFermatResidueDescentStokes

/-! A smooth ambient exact correction preserves the official period on every
closed smooth chain. The correction needed for a pure representative can
therefore be chosen independently of the already computed tube integral. -/
namespace OMA.FermatFourfold.Pham.GlobalResidue
open OMA.S_wp_hodge_conjecture OMA.SmoothStokes OMA.HodgeFourCycles
noncomputable section
attribute [local irreducible] mixed form correction

theorem mixed_boundary_smooth {b : Chain 5 (HSpace 5)} (hb : IsSmoothChain b) (hx : ChainIn cubic b) :
    period mixed (boundary 4 b) = 0 :=
  period_boundary_of_tangentially_closed (mixed_smooth 1)
    (fun hg _ hu => mixed_tangentially_closed hg hu) hb hx

theorem period_sub_exact (B : AmbientForm (HSpace 5) 3) (hB : ContDiff ℝ 2 B)
    (c : Chain 4 (HSpace 5)) (hs : IsSmoothChain c) (hc : boundary 3 c = 0) :
    period (mixed - extDeriv B) c = period mixed c := by
  have hd : Continuous (extDeriv B) := (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ
    (HSpace 5) ℂ).continuous.comp (hB.continuous_fderiv (by norm_num))
  have hz : period (extDeriv B) c = 0 := (chainIntegral_eq_period _ _).symm.trans
    (integral_extDeriv_on_cycle B (hB.of_le (by norm_num)) c hs hc)
  have h := period_add_of_continuous (mixed - extDeriv B) (extDeriv B)
    ((mixed_smooth 1).continuous.sub hd) hd c hs
  rw [sub_add_cancel,hz,add_zero] at h
  exact h.symm

theorem corrected_period_eq_tube (B : AmbientForm (HSpace 5) 3) (hB : ContDiff ℝ 2 B)
    (R : ℝ) (hR : 0 < R) (hS : R ≤ 1/2) :
    period (mixed - extDeriv B) cycle.val = tubePeriod R cycle.val :=
  (period_sub_exact B hB cycle.val cycle_smooth cycle.property.2).trans
    (ResidueChart.mixed_period_eq_tube R hR hS)

theorem extracted_component_period_ne_tube (R : ℝ) (hR : 0 < R) (hS : R ≤ 1/2) :
    period form cycle.val ≠ tubePeriod R cycle.val := by
  rw [← ResidueChart.mixed_period_eq_tube R hR hS]
  exact CorrectionDensity.cycle_form_period_ne_mixed

end
end OMA.FermatFourfold.Pham.GlobalResidue
