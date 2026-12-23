import HodgeFermatResidueDescentContinuous
import HodgeFermatResidueExactPeriod
import HodgeFermatResiduePotentialExtension

/-! The descended global residue integral and the effect of a solution of
the six local potential equations on the entire official homology. -/
namespace OMA.FermatFourfold.Pham
open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles MeasureTheory
noncomputable section

/-- The functional on continuous singular homology attains the normalized
double-pole integral on the actual Pham class, for every allowed radius. -/
theorem mixed_homology_tube (R : ℝ) (hR : 0 < R) (hS : R ≤ 1/2) :
    mixedHomologyPeriod (fourCycleClass cubic cycle) = tubePeriod R cycle.val ∧
      mixedHomologyPeriod (fourCycleClass cubic cycle) ≠ 0 := by
  rw [mixedHomologyPeriod_apply cycle cycle_smooth]
  exact ⟨ResidueChart.mixed_period_eq_tube R hR hS,ResidueChart.mixed_period_ne_zero⟩

theorem mixed_homology_value :
    mixedHomologyPeriod (fourCycleClass cubic cycle) =
      (2/9 : ℂ) * ((1 - cubicRoot)^5 *
        ((∫ x in OMA.S_wp_hodge_conjecture.stdSimplex 4, density x : ℝ) : ℂ)) := by
  rw [(mixed_homology_tube (1/2) (by norm_num) le_rfl).1,
    (cycle_tubePeriod (1/2) (by norm_num) le_rfl).1,cycle_affineForm_period]

/-- Given an ambient solution of the (4,0) potential equation, the official
(3,1) test represents the same functional on every smooth representative. -/
theorem corrected_official_residue {B : AmbientForm (HSpace 5) 3}
    (hB : GlobalResidue.ChartPotential B) :
    OffDiagonalTest cubic 4 2 (GlobalResidue.mixed - extDeriv B) ∧
      (∀ c : fourCycles cubic, IsSmoothChain c.val →
        mixedHomologyPeriod (fourCycleClass cubic c) = period (GlobalResidue.mixed - extDeriv B) c.val) ∧
      (∀ R : ℝ, 0 < R → R ≤ 1/2 →
        period (GlobalResidue.mixed - extDeriv B) cycle.val = tubePeriod R cycle.val) := by
  refine ⟨GlobalResidue.corrected_offDiagonal hB,fun c hc => ?_,fun R hR hS => ?_⟩
  · exact (mixedHomologyPeriod_apply c hc).trans
      (GlobalResidue.period_sub_exact B (hB.smooth 2) c.val hc c.property.2).symm
  · exact GlobalResidue.corrected_period_eq_tube B (hB.smooth 2) R hR hS

/-- The remaining analytic construction may be made on any one open
neighborhood of the cubic; the official test is globally smooth on matrix space. -/
theorem official_residue_of_neighborhood_potential {U : Set (HSpace 5)}
    {B : AmbientForm (HSpace 5) 3} (hU : IsOpen U) (hx : cubic ⊆ U)
    (hB : GlobalResidue.ChartPotentialOn U B) :
    ∃ ω : AmbientForm (HSpace 5) 4, OffDiagonalTest cubic 4 2 ω ∧
      (∀ c : fourCycles cubic, IsSmoothChain c.val →
        mixedHomologyPeriod (fourCycleClass cubic c) = period ω c.val) ∧
      (∀ R : ℝ, 0 < R → R ≤ 1/2 → period ω cycle.val = tubePeriod R cycle.val) := by
  obtain ⟨B',hB',_⟩ := hB.exists_global hU hx
  exact ⟨GlobalResidue.mixed - extDeriv B',corrected_official_residue hB'⟩

end
end OMA.FermatFourfold.Pham
