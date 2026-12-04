import HodgeProjectiveDegreeFour
import HodgeProjectivePlaneDegreeCheck
import HodgeProjectiveAmbientFrames

/-! # The ambient hyperplane square from homogeneous simplex frames

For simplices on the standard coordinate plane, use the zero extensions of
the normalized plane frames. This makes the restriction of the ambient Chern
cocycle agree on each supported triangle with the plane cocycle itself.
-/

namespace OMA.ProjectiveDegreeFour
open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles OMA.Chern
open OMA.ProjectorCells OMA.SegreGeometry OMA.ProjectivePlaneDegree
open OMA.SegreQuadratic
noncomputable section

private def cutSimplex {k} (s : Simplex k (HSpace 5)) : Simplex k (HSpace 2) :=
  ⟨cutMatrix ∘ s, (continuous_pi fun _ => continuous_apply _).comp s.continuous⟩

private def padded {k} (s : Simplex k (HSpace 2)) : Simplex k (HSpace 5) :=
  ⟨padMatrix ∘ s, by
    apply Continuous.comp _ s.continuous
    apply continuous_pi
    rintro ⟨i,j⟩
    by_cases hi : i.val < 3 <;> by_cases hj : j.val < 3 <;>
      simp [padMatrix,hi,hj] <;> (first | exact continuous_apply _ | exact continuous_const)⟩

private theorem cut_padded {k} (s : Simplex k (HSpace 2)) : cutSimplex (padded s) = s :=
  ContinuousMap.ext fun t => cut_pad (s t)

private theorem padVector_cont : Continuous padVector := by
  apply continuous_pi
  intro i
  by_cases hi : i.val < 3 <;> simp [padVector,hi] <;> (first | exact continuous_apply _ | exact continuous_const)

private theorem padVector_smul (r : ℂ) (v : Fin 3 → ℂ) : padVector (r • v) = r • padVector v := by
  funext j
  by_cases hj : j.val < 3 <;> simp [padVector, hj]

/-- Make a choice of ambient frames extending the specific choices on the standard plane. -/
def compatibleFrames (F : FrameSystem (points 5)) : FrameSystem (points 5) := by
  classical
  intro k s hs
  by_cases h : Supported projectorPlane (cutSimplex s) ∧ padded (cutSimplex s) = s
  · let V := planeFrameSystem (cutSimplex s) h.1
    refine ⟨⟨padVector ∘ V.vec, padVector_cont.comp V.vec.continuous⟩,
        fun t => padVector_ne_zero (V.nonzero t), ?_⟩
    intro t
    change projPt (padVector (V.vec t)) = s t
    rw [← pad_projPt, V.projects]
    exact DFunLike.congr_fun h.2 t
  · exact F s hs

private theorem padded_supported {k} {s : Simplex k (HSpace 2)} (hs : Supported projectorPlane s) :
    Supported (points 5) (padded s) := fun t => (standardInclusion ⟨s t,hs t⟩).property

private theorem compatible_vec {k} (F : FrameSystem (points 5)) (s : Simplex k (HSpace 2))
    (hs : Supported projectorPlane s) (t : BarySimplex k) :
    (compatibleFrames F (padded s) (padded_supported hs)).vec t =
      padVector ((planeFrameSystem s hs).vec t) := by
  have hc : Supported projectorPlane (cutSimplex (padded s)) := (cut_padded s).symm ▸ hs
  have he := congrArg padded (cut_padded s)
  simp only [compatibleFrames, dif_pos (And.intro hc he)]
  change padVector ((planeFrameSystem (cutSimplex (padded s)) hc).vec t) = _
  let read (q : {v : Simplex k (HSpace 2) // Supported projectorPlane v}) :=
    padVector ((planeFrameSystem q.val q.property).vec t)
  exact congrArg read (Subtype.ext (cut_padded s) :
      (⟨cutSimplex (padded s), hc⟩ : {v : Simplex k (HSpace 2) // Supported projectorPlane v}) = ⟨s,hs⟩)

private theorem edgeRatio_padded (F : FrameSystem (points 5)) (s : Simplex 2 (HSpace 2))
    (hs : Supported projectorPlane s) (i : Fin 3) :
    frameRatio ((compatibleFrames F (padded s) (padded_supported hs)).pull i.succAbove)
        (compatibleFrames F _ (face_supported (padded_supported hs) i)) =
      frameRatio ((planeFrameSystem s hs).pull i.succAbove) (planeFrameSystem _ (face_supported hs i)) := by
  ext t
  apply frameRatio_of_smul
  let q := _root_.stdSimplex.map i.succAbove t
  change (compatibleFrames F (padded s) _).vec q = _ •
    (compatibleFrames F (padded (simplexFace s i)) _).vec t
  rw [compatible_vec F s hs, compatible_vec F (simplexFace s i) (face_supported hs i)]
  rw [← padVector_smul]
  exact congrArg padVector (frameRatio_smul ((planeFrameSystem s hs).pull i.succAbove)
    (planeFrameSystem _ (face_supported hs i)) t)

/-- Pulling the ambient hyperplane cocycle back to the coordinate plane gives
the previously normalized cocycle on each supported triangle. -/
theorem compatible_hyperplane (F : FrameSystem (points 5)) (s : Simplex 2 (HSpace 2))
    (hs : Supported projectorPlane s) :
    chernCochain (compatibleFrames F) (imageSimplexOn standardInclusion s hs) = hyperplaneCochain s := by
  change chernCochain (compatibleFrames F) (padded s) = chernCochain planeFrameSystem s
  rw [chernCochain_eq _ (padded_supported hs) (compatibleFrames F (padded s) (padded_supported hs)),
    chernCochain_eq _ hs (planeFrameSystem s hs)]
  have e (i : Fin 3) := congrArg logIncrement (edgeRatio_padded F s hs i)
  exact congrArg periodCoefficient (congrArg₂ (· + ·) (congrArg₂ (· - ·) (e 0) (e 1)) (e 2))

/-- A Chern cochain for the ambient hyperplane class restricting to the fixed
representative on the coordinate plane. -/
def geometricHyperplane := chernCochain (compatibleFrames (ambientFrameSystem 5))

theorem geometricHyperplane_closed : IsTwoCocycleOn (points 5) geometricHyperplane :=
  chernCochain_closed _

/-- The normalized cellular degree is evaluation against the actual cup square
of the homogeneous-frame hyperplane cocycle on projective five-space. -/
theorem geometricHyperplane_square : cupSquareDegree geometricHyperplane_closed = ambientDegree := by
  apply LinearMap.ext
  intro x
  obtain ⟨r,rfl⟩ := standardClass_generates x
  rw [map_smul, map_smul]
  change r • cupSquareDegree geometricHyperplane_closed
      (moveFourHomology standardInclusion (fourCycleClass _ namedPlaneCycle)) =
    r • ambientDegree (moveFourHomology standardInclusion (fourCycleClass _ namedPlaneCycle))
  rw [cupSquareDegree_move standardInclusion hyperplaneCochain_closed geometricHyperplane_closed
    (compatible_hyperplane (ambientFrameSystem 5)),ambientDegree_standard]
  exact congrArg (r • ·) hyperplaneSquareDegree_named

/-- The ambient square gives the normalized degree for every choice of homogeneous
simplex frames, by invariance under changing the frame system. -/
theorem chernSquare_eq_ambientDegree (F : FrameSystem (points 5)) :
    cupSquareDegree (chernCochain_closed F) = ambientDegree :=
  (chernSquareDegree_independent F (compatibleFrames (ambientFrameSystem 5))).trans geometricHyperplane_square

end
end OMA.ProjectiveDegreeFour
