import HodgeLineBundleFrames
import HodgeChernCocycle

namespace OMA.HodgeLineBundle

open OMA.Chern OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles OMA.SegreGeometry
open OMA.SegreProducts OMA.SegreChains OMA.SegreTransport OMA.SegreQuadratic
open OMA.ProjectiveLineCycle OMA.SegreAssembly

variable {k : ℕ} {s : Simplex k (HSpace 2 × HSpace 2)}

private theorem left_plane (hs : ∀ t, s t ∈ lineSquare) :
    ∀ t, leftSimplex s t ∈ projectorPlane := fun t => planeCoordinates_subset _ (hs t).1

private theorem right_plane (hs : ∀ t, s t ∈ lineSquare) :
    ∀ t, rightSimplex s t ∈ projectorPlane := fun t => planeCoordinates_subset _ (hs t).2

private theorem output_plane (hs : ∀ t, s t ∈ lineSquare) :
    ∀ t, imageSimplexOn quadraticMap s hs t ∈ projectorPlane :=
  fun t => (quadraticMap ⟨s t,hs t⟩).property

private noncomputable def squareFrame (F : FrameSystem projectorPlane) (hs : ∀ t, s t ∈ lineSquare) :
    SimplexFrame (imageSimplexOn quadraticMap s hs) :=
  productSimplexFrame hs (F _ (left_plane hs)) (F _ (right_plane hs))

/-- The correction on each edge compares its product frame with the chosen
frame on its quadratic image. A single value is used by every incident triangle. -/
noncomputable def squareGauge (F : FrameSystem projectorPlane)
    (e : Simplex 1 (HSpace 2 × HSpace 2)) : ℚ := by
  classical
  exact if he : ∀ t, e t ∈ lineSquare then
    periodCoefficient (logIncrement (frameRatio (squareFrame F he) (F _ (output_plane he))))
    else 0

private theorem value_product {s : Simplex 2 (HSpace 2 × HSpace 2)}
    (hs : ∀ t, s t ∈ lineSquare) (u : SimplexFrame (leftSimplex s))
    (v : SimplexFrame (rightSimplex s))
    (U : ∀ i : Fin 3, SimplexFrame (simplexFace (leftSimplex s) i))
    (V : ∀ i : Fin 3, SimplexFrame (simplexFace (rightSimplex s) i)) :
    triangleValue (productSimplexFrame hs u v)
      (fun i => productSimplexFrame (s := simplexFace s i) (fun _ => hs _) (U i) (V i)) =
      triangleValue u U + triangleValue v V := by
  have h (i : Fin 3) :
      logIncrement (frameRatio ((productSimplexFrame hs u v).pull i.succAbove)
        (productSimplexFrame (s := simplexFace s i) (fun t => hs _) (U i) (V i))) =
        logIncrement (frameRatio (u.pull i.succAbove) (U i)) +
        logIncrement (frameRatio (v.pull i.succAbove) (V i)) := by
    exact (congrArg logIncrement (productSimplexFrame_ratio (s := simplexFace s i)
      (fun _ => hs _) (u.pull i.succAbove) (U i) (v.pull i.succAbove) (V i))).trans
      (logIncrement_mul _ _ (frameRatio_ne _ _) (frameRatio_ne _ _))
  simp only [triangleValue,h]
  ring

/-- The cohomological quadratic pullback identity on the official carrier.
The edge correction is explicitly given by logarithmic changes of frame. -/
theorem quadratic_chern_pullback (F : FrameSystem projectorPlane) :
    quadraticPullbackAdditive (chernCochain F) := by
  classical
  refine ⟨squareGauge F,fun s hs => ?_⟩
  let u := F _ (left_plane hs)
  let v := F _ (right_plane hs)
  let U (i : Fin 3) := F (simplexFace (leftSimplex s) i) (fun t => left_plane hs _)
  let V (i : Fin 3) := F (simplexFace (rightSimplex s) i) (fun t => right_plane hs _)
  let W := productSimplexFrame hs u v
  let oldEdge (i : Fin 3) := squareFrame F (s := simplexFace s i) (fun t => hs _)
  let newEdge (i : Fin 3) := F (simplexFace (imageSimplexOn quadraticMap s hs) i)
    (fun t => output_plane hs _)
  have eprod : triangleValue W oldEdge = triangleValue u U + triangleValue v V :=
    value_product hs u v U V
  have egauge (i : Fin 3) : squareGauge F (simplexFace s i) =
      periodCoefficient (logIncrement (frameRatio (oldEdge i) (newEdge i))) := by
    rw [squareGauge,dif_pos (show ∀ t, simplexFace s i t ∈ lineSquare from fun t => hs _)]
    rfl
  rw [pullOnCarrier_apply quadraticMap _ s hs, productTwo,
    chernCochain_eq F (output_plane hs) W, chernCochain_eq F (left_plane hs) u,
    chernCochain_eq F (right_plane hs) v]
  change periodCoefficient (triangleValue W newEdge) -
    (periodCoefficient (triangleValue u U) + periodCoefficient (triangleValue v V)) = _
  rw [triangleValue_change_edges W oldEdge newEdge,eprod]
  simp only [coboundaryOne,egauge,map_add,map_sub,add_sub_cancel_left]
  rfl

end OMA.HodgeLineBundle
