import HodgeSmoothNeighborhoodRetraction
import HodgeFermatGlobalResidueLocalChart
import HodgeFermatInfinityFibres

namespace OMA.FermatFourfold.Pham.GlobalResidue.ClosedChart
open OMA.S_wp_hodge_conjecture Set

/-- A single ambient smooth map retracts an open neighborhood of the entire
projective cubic in the official projector coordinates. -/
theorem exists_smooth_neighborhood_retraction :
    ∃ (r : HSpace 5 → HSpace 5) (U : Set (HSpace 5)), (∀ k : ℕ, ContDiff ℝ k r) ∧
      IsOpen U ∧ cubic ⊆ U ∧ MapsTo r U cubic ∧ EqOn r id cubic := by
  obtain ⟨r,hs,hf,ho⟩ := OMA.SmoothNeighborhood.exists_global_map Infinity.cubic_compact
    (fun _ hx => exists_smooth_retraction_germ hx)
  exact ⟨r,interior (r ⁻¹' cubic),hs,isOpen_interior,ho,
    fun _ hx => (interior_subset : interior (r ⁻¹' cubic) ⊆ r ⁻¹' cubic) hx,hf⟩

end OMA.FermatFourfold.Pham.GlobalResidue.ClosedChart
