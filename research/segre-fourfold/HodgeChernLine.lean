import HodgeChernPlane
import HodgeTriangleWinding

namespace OMA.Chern
open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles OMA.SegreGeometry OMA.SegreProducts
open OMA.ProjectiveLineCycle OMA.LineWinding OMA.SegreChains

private noncomputable def lineFrame : SimplexFrame lineSimplex :=
  ⟨⟨lift,by
    apply continuous_pi
    intro i
    fin_cases i
    · exact boundaryCoordinate.continuous
    · have c (j : Fin 3) : Continuous (fun t : BarySimplex 2 => t.val j) :=
        (continuous_apply j).comp continuous_subtype_val
      exact Complex.continuous_ofReal.comp ((c 0).min ((c 1).min (c 2)))
    · exact continuous_const⟩,lift_ne_zero,fun _ => rfl⟩

private noncomputable def infinityFrame {k : ℕ} {s : Simplex k (HSpace 2)}
    (h : s = ContinuousMap.const _ infinityPoint) : SimplexFrame s :=
  ⟨ContinuousMap.const _ ![1,0,0],fun _ e => one_ne_zero (congrFun e 0),
    fun t => by rw [h]; rfl⟩

private theorem lineFrame_ratio (i : Fin 3) :
    frameRatio (lineFrame.pull i.succAbove) (infinityFrame (lineSimplex_face i)) =
      simplexFace boundaryCoordinate i := by
  ext t
  apply frameRatio_of_smul
  let x := _root_.stdSimplex.map i.succAbove t
  have h : triangleMin x = 0 := (lineSimplex_eq_infinity_iff x).mp
    (DFunLike.congr_fun (lineSimplex_face i) t)
  change lift x = lift x 0 • (![1,0,0] : Fin 3 → ℂ)
  funext j
  fin_cases j <;> simp [lift,h]

/-- The correction from an arbitrary choice of edge frame cancels against the
constant triangle in the unnormalized fundamental cycle. -/
theorem chern_value_line (F : FrameSystem projectorPlane) :
    chainValue (chernCochain F) explicitLineCycle.val = 1 := by
  let c : Simplex 2 (HSpace 2) := ContinuousMap.const _ infinityPoint
  let v : SimplexFrame c := infinityFrame rfl
  let E (i : Fin 3) := infinityFrame (lineSimplex_face i)
  have hs : Supported projectorPlane lineSimplex :=
    fun t => planeCoordinates_subset _ (lineSimplex_mem t)
  have hc : Supported projectorPlane c :=
    fun _ => ⟨![1,0,0],fun e => one_ne_zero (congrFun e 0),rfl⟩
  let d := edgeValue F (face_supported hc 0) (v.pull (0 : Fin 3).succAbove)
  have correction (i : Fin 3) :
      logIncrement (frameRatio (E i) (F _ (face_supported hs i))) = d := by
    apply edgeValue_congr
    · exact lineSimplex_face i
    · rfl
  have lineVal : triangleValue lineFrame E = period := by
    have h (i : Fin 3) := congrArg logIncrement (lineFrame_ratio i)
    exact (congrArg₂ (· + ·) (congrArg₂ (· - ·) (h 0) (h 1)) (h 2)).trans line_boundary_winding
  have constVal : triangleValue v (fun i => F _ (face_supported hc i)) = d := by
    change d - d + d = d
    abel
  change chainValue (chernCochain F) (unitChain lineSimplex - unitChain c) = 1
  rw [map_sub]
  simp only [unitChain,chainValue_single,one_mul]
  rw [chernCochain_eq F hs lineFrame,chernCochain_eq F hc v,constVal,
    triangleValue_change_edges lineFrame E _,lineVal,correction,correction,correction]
  simp [periodCoefficient_period]

theorem hyperplaneCochain_normalized_line : normalizeTwo hyperplaneCochain lineSimplex = 1 :=
  (explicitLineCycle_value hyperplaneCochain).symm.trans (chern_value_line planeFrameSystem)

end OMA.Chern
