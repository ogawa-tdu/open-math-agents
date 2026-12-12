import HodgeFermatGeometricDegree

/-! # An oriented two-cycle on a projective line

Apply any injective linear map to the two homogeneous coordinates of the
oriented line triangle. All three boundary edges represent the same point at
infinity. Evaluation of the hyperplane cocycle is computed by the winding of
the first homogeneous coordinate around those edges.
-/

namespace OMA.FermatFourfold.SharedLine

open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles OMA.ProjectorCells OMA.HolomorphicSurface
open OMA.SegreChains OMA.SegreProducts OMA.Chern OMA.LineWinding OMA.ProjectiveLineCycle
open OMA.ProjectiveDegreeFour

noncomputable section

variable {n : ℕ}
private abbrev Domain := Fin 2 → ℂ
private abbrev Target (n : ℕ) := Fin (n+1) → ℂ

private def pole : Domain := ![1,0]

private theorem pole_ne : pole ≠ 0 := fun h => one_ne_zero (congrFun h 0)

private def triangleLift : Simplex 2 Domain :=
  ⟨fun t => ![boundaryCoordinate t,(triangleMin t : ℂ)], by
    apply continuous_pi
    intro i
    fin_cases i
    · exact boundaryCoordinate.continuous
    · have c (j : Fin 3) : Continuous (fun t : BarySimplex 2 => t.val j) :=
        (continuous_apply j).comp continuous_subtype_val
      exact Complex.continuous_ofReal.comp ((c 0).min ((c 1).min (c 2)))⟩

private theorem lift_ne (t : BarySimplex 2) : triangleLift t ≠ 0 := by
  intro h
  apply lift_ne_zero t
  funext i
  fin_cases i
  · exact congrFun h 0
  · exact congrFun h 1
  · rfl

private theorem lift_face (i : Fin 3) (t : BarySimplex 1) :
    simplexFace triangleLift i t = simplexFace boundaryCoordinate i t • pole := by
  let x := _root_.stdSimplex.map i.succAbove t
  have h : triangleMin x = 0 := (lineSimplex_eq_infinity_iff x).mp
    (DFunLike.congr_fun (lineSimplex_face i) t)
  change ![boundaryCoordinate x,(triangleMin x : ℂ)] = boundaryCoordinate x • pole
  rw [h]
  funext j
  fin_cases j <;> simp [pole]

variable (A : Domain →ₗ[ℂ] Target n) (hA : Function.Injective A)

private def lineTriangle : Simplex 2 (HSpace n) :=
  ⟨fun t => projPt (A (triangleLift t)), by
    apply continuous_iff_continuousAt.mpr
    intro t
    have hn : A (triangleLift t) ≠ 0 := fun h => lift_ne t (hA (h.trans A.map_zero.symm))
    exact (differentiableAt_projPt hn).continuousAt.comp
      (f := fun u => A (triangleLift u)) (A.toContinuousLinearMap.continuous.comp triangleLift.continuous).continuousAt⟩

private def infinity := projPt (A pole)

private theorem lineTriangle_face (i : Fin 3) :
    simplexFace (lineTriangle A hA) i = ContinuousMap.const _ (infinity A) := by
  ext t : 1
  change projPt (A (simplexFace triangleLift i t)) = projPt (A pole)
  rw [lift_face, map_smul]
  apply projector_scale
  intro h
  have he := lift_face i t
  rw [h, zero_smul] at he
  exact lift_ne _ he

private theorem lineTriangle_supported (t : BarySimplex 2) :
    lineTriangle A hA t ∈ projectivized A.range :=
  ⟨_, ⟨triangleLift t,rfl⟩, fun h => lift_ne t (hA (h.trans A.map_zero.symm)), rfl⟩

include hA in
private theorem infinity_supported : infinity A ∈ projectivized A.range :=
  ⟨_, ⟨pole,rfl⟩, fun h => pole_ne (hA (h.trans A.map_zero.symm)), rfl⟩

/-- A two-cycle in the actual supported chains on the embedded projective line. -/
def lineCycle : twoCycles (projectivized A.range) :=
  ⟨unitChain (lineTriangle A hA) - unitChain (ContinuousMap.const _ (infinity A)),
    (chainsIn _ 2).sub_mem (unitChain_in _ (lineTriangle_supported A hA))
      (unitChain_in _ (fun _ => infinity_supported A hA)), by
    change boundary 1 (unitChain _ - unitChain _) = 0
    rw [map_sub, unit_boundary2, unit_boundary2]
    simp only [lineTriangle_face]
    exact sub_self _⟩

private def triangleFrame : SimplexFrame (lineTriangle A hA) :=
  ⟨⟨fun t => A (triangleLift t), A.toContinuousLinearMap.continuous.comp triangleLift.continuous⟩,
    fun t h => lift_ne t (hA (h.trans A.map_zero.symm)), fun _ => rfl⟩

private def poleFrame {k : ℕ} {s : Simplex k (HSpace n)} (h : s = ContinuousMap.const _ (infinity A)) :
    SimplexFrame s := ⟨ContinuousMap.const _ (A pole),
      fun _ h => pole_ne (hA (h.trans A.map_zero.symm)), fun t => by rw [h]; rfl⟩

private theorem edge_frame_ratio (i : Fin 3) :
    frameRatio ((triangleFrame A hA).pull i.succAbove) (poleFrame A hA (lineTriangle_face A hA i)) =
      simplexFace boundaryCoordinate i := by
  ext t
  apply frameRatio_of_smul
  change A (simplexFace triangleLift i t) = simplexFace boundaryCoordinate i t • A pole
  rw [lift_face, map_smul]

/-- Its evaluation is one for any chosen homogeneous frame system on a containing carrier. -/
theorem lineCycle_chern {Y : Set (HSpace n)} (F : FrameSystem Y) (hY : projectivized A.range ⊆ Y) :
    chainValue (chernCochain F) (lineCycle A hA).val = 1 := by
  let c : Simplex 2 (HSpace n) := ContinuousMap.const _ (infinity A)
  let v : SimplexFrame c := poleFrame A hA rfl
  let e (i : Fin 3) := poleFrame A hA (lineTriangle_face A hA i)
  have hs : Supported Y (lineTriangle A hA) := fun t => hY (lineTriangle_supported A hA t)
  have hc : Supported Y c := fun _ => hY (infinity_supported A hA)
  let d := edgeValue F (face_supported hc 0) (v.pull (0 : Fin 3).succAbove)
  have correction (i : Fin 3) : logIncrement (frameRatio (e i) (F _ (face_supported hs i))) = d := by
    apply edgeValue_congr
    · exact lineTriangle_face A hA i
    · rfl
  have hv : triangleValue (triangleFrame A hA) e = OMA.Chern.period := by
    have h (i : Fin 3) := congrArg logIncrement (edge_frame_ratio A hA i)
    exact (congrArg₂ (· + ·) (congrArg₂ (· - ·) (h 0) (h 1)) (h 2)).trans line_boundary_winding
  have hconst : triangleValue v (fun i => F _ (face_supported hc i)) = d := by
    change d - d + d = d
    abel
  change chainValue (chernCochain F) (unitChain (lineTriangle A hA) - unitChain c) = 1
  rw [map_sub]
  simp only [unitChain,chainValue_single,one_mul]
  rw [chernCochain_eq F hs (triangleFrame A hA), chernCochain_eq F hc v, hconst,
    triangleValue_change_edges (triangleFrame A hA) e _, hv, correction, correction, correction]
  simp [periodCoefficient_period]

theorem lineCarrier_subset_points : projectivized A.range ⊆ points n := by
  rintro _ ⟨u,_,hu,rfl⟩
  exact ⟨u,hu,rfl⟩

/-- Geometric hyperplane degree of the line class in the official projector model of ℙ⁵. -/
theorem lineCycle_degree (A : Domain →ₗ[ℂ] Target 5) (hA : Function.Injective A)
    (h : IsTwoCocycleOn (projectivized A.range) geometricHyperplane) :
    curveEvaluation h (twoCycleClass _ (lineCycle A hA)) = 1 :=
  lineCycle_chern A hA _ (lineCarrier_subset_points A)

theorem lineCarrier_subset_plane (A : Domain →ₗ[ℂ] Target 5) (P : PlaneData)
    (h : A.range ≤ P.embedding.toLinearMap.range) : projectivized A.range ⊆ P.carrier := by
  rintro _ ⟨u,hu,hn,rfl⟩
  exact ⟨u, h hu, hn, rfl⟩

end
end OMA.FermatFourfold.SharedLine
