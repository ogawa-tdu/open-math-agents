import HodgeFermatPlanes
import HodgeLinearPlaneAtlas
import HodgeSurfacePeriods

namespace OMA.FermatFourfold

open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles OMA.HolomorphicSurface

/-- Every paired-coordinate Fermat plane admits the surface charts used by the period test. -/
theorem PlaneData.hasSurfaceCharts (P : PlaneData) : HasSurfaceCharts cubic P.carrier :=
  hasSurfaceCharts_projectivized_range _ P.embedding_injective P.carrier_subset_cubic

/-- A smooth four-cycle supported on one Fermat plane satisfies the official fourfold
Hodge-cycle predicates, including vanishing against every off-diagonal test form. -/
theorem PlaneData.cycle_mem_hodge (P : PlaneData) {c : Chain 4 (HSpace 5)}
    (hs : IsSmoothChain c) (hP : ChainIn P.carrier c) (hc : IsCycle c) :
    c ∈ fourfoldHodgeCycles cubic :=
  mem_fourfoldHodgeCycles.mpr ⟨fun s hn t => P.carrier_subset_cubic (hP s hn t), hs, hc,
    fun _ hω => period_eq_zero (r := 2) P.hasSurfaceCharts hω hs hP⟩

/-- In particular, the exact 21-plane list can be used simultaneously, with arbitrary
rational multiplicities and orientations. -/
theorem yangYu_combination_mem_hodge (c : Fin 21 → Chain 4 (HSpace 5))
    (hs : ∀ i, IsSmoothChain (c i)) (hP : ∀ i, ChainIn (yangYuPlane i).carrier (c i))
    (hc : ∀ i, IsCycle (c i)) (q : Fin 21 → ℚ) :
    (∑ i, q i • c i) ∈ fourfoldHodgeCycles cubic :=
  Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ((yangYuPlane i).cycle_mem_hodge
    (hs i) (hP i) (hc i))

def yangYuSupport : Set (HSpace 5) := ⋃ i, (yangYuPlane i).carrier

theorem yangYuSupport_subset : yangYuSupport ⊆ cubic :=
  Set.iUnion_subset fun i => (yangYuPlane i).carrier_subset_cubic

theorem smallSupport_yangYu : SmallSupport 5 2 yangYuSupport := by
  simpa [yangYuSupport, PlaneData.carrier] using smallSupport_plane_union Finset.univ
    (fun i => (yangYuPlane i).embedding.toLinearMap) (fun i _ => (yangYuPlane i).embedding_injective)

end OMA.FermatFourfold
