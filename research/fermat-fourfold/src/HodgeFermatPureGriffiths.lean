import HodgeFermatResidueGraphPotential
import HodgeFermatResidueIntrinsicPotential
import HodgeFermatResidueAtlasExtension
import HodgeFermatResidueHomologyTest

/-! An official pure residue on the Fermat cubic with the prescribed
nonzero double-pole period on the closed Pham cycle. -/
namespace OMA.FermatFourfold.Pham
open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles GlobalResidue
noncomputable section

theorem exists_griffiths_potential : ∃ B, ChartPotential B := by
  obtain ⟨B,hs,he⟩ := exists_ambient_extension intrinsicPotential intrinsicPotential_smooth
    (fun A C _ hz => intrinsicPotential_overlap A C hz)
  exact ⟨B,graphPotential_to_chartPotential intrinsicPotential B hs he
    (fun A _ hz => intrinsicPotential_pure A hz)
    (fun A _ hz => intrinsicPotential_derivative A hz)⟩

/-- Remove the (4,0) correction by an exact ambient form. All the
periods on smooth cycles are independent of the chosen extension. -/
def griffithsTest : AmbientForm (HSpace 5) 4 :=
  GlobalResidue.mixed - extDeriv exists_griffiths_potential.choose

theorem griffithsTest_spec :
    OffDiagonalTest cubic 4 2 griffithsTest ∧
      (∀ c : fourCycles cubic, IsSmoothChain c.val →
        mixedHomologyPeriod (fourCycleClass cubic c) = period griffithsTest c.val) ∧
      (∀ R : ℝ, 0 < R → R ≤ 1/2 → period griffithsTest cycle.val = tubePeriod R cycle.val) :=
  corrected_official_residue exists_griffiths_potential.choose_spec

theorem griffithsTest_type {d : ℕ} {U : Set (HChartSpace d)} {g : HChartSpace d → V}
    (hg : HolLiftInto cubic U g) {u : HChartSpace d} (hu : u ∈ U) (a : ℂ) (v : Fin 4 → HChartSpace d) :
    let G := fun t => projPt (g t)
    let D := fderiv ℝ G u
    griffithsTest (G u) (fun i => D (a • v i)) =
      (a^3 * (star a)^1) * griffithsTest (G u) (fun i => D (v i)) :=
  corrected_type exists_griffiths_potential.choose_spec hg hu a v

theorem griffithsTest_pham_ne_zero : period griffithsTest cycle.val ≠ 0 := by
  rw [← griffithsTest_spec.2.1 cycle cycle_smooth]
  exact (mixed_homology_tube (1/2) (by norm_num) le_rfl).2

end
end OMA.FermatFourfold.Pham
