import HodgeChernCocycle
import HodgeSimplexFrames

namespace OMA.Chern
open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles OMA.SegreGeometry

noncomputable def planeFrameSystem : FrameSystem projectorPlane := by
  intro k s hs
  let e := OMA.ProjectiveFrames.exists_simplexFrame s hs
  exact ⟨e.choose,fun t => (e.choose_spec t).1,fun t => (e.choose_spec t).2⟩

/-- The dual tautological line on the projector plane gives this degree-two cochain. -/
noncomputable def hyperplaneCochain := chernCochain planeFrameSystem

theorem hyperplaneCochain_closed : IsTwoCocycleOn projectorPlane hyperplaneCochain :=
  chernCochain_closed planeFrameSystem

end OMA.Chern
