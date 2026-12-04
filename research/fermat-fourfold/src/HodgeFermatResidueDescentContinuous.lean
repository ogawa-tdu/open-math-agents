import HodgeFermatResidueDescent
import HodgeFermatResidueDescentStokes
import HodgeFermatResidueNeighborhood
import HodgeFermatGlobalResidueClosed
import HodgeSmoothRelativeFilling

/-! Integration of the closed mixed Griffiths representative on the official
rational singular homology of the Fermat cubic fourfold. -/
namespace OMA.FermatFourfold.Pham
open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles
noncomputable section

/-- Every continuous supported filling of a smooth boundary in the Fermat
cubic can be replaced by a smooth supported filling with exactly the same boundary. -/
theorem cubic_smooth_filling {n : ℕ} (b : Chain (n+1) (HSpace 5)) (hX : ChainIn cubic b)
    (hb : IsSmoothChain (boundary n b)) :
    ∃ b' : Chain (n+1) (HSpace 5), IsSmoothChain b' ∧ ChainIn cubic b' ∧
      boundary n b' = boundary n b := by
  obtain ⟨r,U,hr,hu,hinc,hmap,hfix⟩ := GlobalResidue.ClosedChart.exists_smooth_neighborhood_retraction
  exact OMA.SmoothRelativeApprox.exists_smooth_filling Infinity.cubic_compact hu hinc hr hmap hfix b hX hb

/-- For a globally C¹ form on the actual cubic, tangential closedness on its
holomorphic charts supplies the boundary condition for the continuous quotient. -/
theorem vanishes_of_tangentially_closed {ω : AmbientForm (HSpace 5) 4}
    (hω : ContDiff ℝ 1 ω)
    (closed : ∀ {U : Set (HChartSpace 4)} {g : HChartSpace 4 → Fin 6 → ℂ},
      HolLiftInto cubic U g → ∀ u ∈ U, ∀ v : Fin 5 → HChartSpace 4,
        extDeriv ω (projPt (g u)) (fun j => fderiv ℝ (fun t => projPt (g t)) u (v j)) = 0) :
    Eigenperiod.VanishesOnSmoothBoundaries cubic ω := by
  intro b hx hb
  obtain ⟨b',hs,hx',he⟩ := cubic_smooth_filling b hx hb
  rw [← he]
  exact period_boundary_of_tangentially_closed hω closed hs hx'

/-- Every official degree-four off-diagonal test on the Fermat cubic descends
uniquely to all of its official fourth rational homology. -/
theorem test_unique_descent {ω : AmbientForm (HSpace 5) 4} (hω : OffDiagonalTest cubic 4 2 ω) :
    ∃! L : FourHomology cubic →ₗ[ℚ] ℂ, ∀ c : fourCycles cubic, IsSmoothChain c.val →
      L (fourCycleClass cubic c) = period ω c.val := by
  apply (unique_descent_iff _).mpr
  intro b hx hb
  obtain ⟨b',hs,hx',he⟩ := cubic_smooth_filling b hx hb
  rw [← he]
  exact period_boundary_of_test hω hs hx'

theorem mixed_vanishes : Eigenperiod.VanishesOnSmoothBoundaries cubic GlobalResidue.mixed :=
  vanishes_of_tangentially_closed (GlobalResidue.mixed_smooth 1)
    (fun hg _ hu v => GlobalResidue.mixed_tangentially_closed hg hu v)

/-- The rational-linear period of the closed mixed Griffiths representative
on the entire official fourth homology. -/
def mixedHomologyPeriod : FourHomology cubic →ₗ[ℚ] ℂ := Eigenperiod.descend mixed_vanishes

theorem mixedHomologyPeriod_apply (c : fourCycles cubic) (hc : IsSmoothChain c.val) :
    mixedHomologyPeriod (fourCycleClass cubic c) = period GlobalResidue.mixed c.val :=
  Eigenperiod.descend_smooth mixed_vanishes c hc

theorem mixedHomologyPeriod_unique (L : FourHomology cubic →ₗ[ℚ] ℂ)
    (hL : ∀ c : fourCycles cubic, IsSmoothChain c.val →
      L (fourCycleClass cubic c) = period GlobalResidue.mixed c.val) :
    L = mixedHomologyPeriod := by
  apply LinearMap.ext
  intro x
  obtain ⟨c,hs,rfl⟩ := exists_smooth_four_representative x
  rw [hL c hs,mixedHomologyPeriod_apply c hs]

/-- A singular cocycle on all continuous four-chains with the mixed integral
on every smooth supported cycle. Its coboundary vanishes on arbitrary
continuous supported five-chains. -/
theorem exists_mixed_cocycle :
    ∃ C : Chain 4 (HSpace 5) →ₗ[ℚ] ℂ,
      (∀ c : fourCycles cubic, IsSmoothChain c.val → C c.val = period GlobalResidue.mixed c.val) ∧
      ∀ b : Chain 5 (HSpace 5), ChainIn cubic b → C (boundary 4 b) = 0 := by
  obtain ⟨C,hC,hb⟩ := exists_cocycle_of_functional mixedHomologyPeriod
  exact ⟨C,fun c hs => (hC c).trans (mixedHomologyPeriod_apply c hs),hb⟩

end
end OMA.FermatFourfold.Pham
