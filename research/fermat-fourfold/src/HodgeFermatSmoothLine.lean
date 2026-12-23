import HodgeChernLine
import HodgeLineProductCap
import HodgeSurfaceLift

/-! # A smooth rational fundamental cycle of the standard projective line

The first homogeneous coordinate winds once along the oriented boundary of the
triangle. The product of the three barycentric coordinates vanishes on all
edges and is nonzero at the barycenter, the sole zero of the first coordinate.
The resulting lift stays nonzero on the entire real affine parameter plane.
-/

namespace OMA.FermatFourfold.SmoothLine

open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles OMA.SegreGeometry OMA.SegreProducts
open OMA.HolomorphicSurface OMA.ProjectiveLineCycle OMA.LineWinding OMA.SegreChains OMA.Chern

noncomputable section

/-- Homogeneous coordinates on the full affine plane of barycentric weights. -/
def polynomialVector (x : Param 2) : Fin 3 → ℂ :=
  let a := 1 - x 0 - x 1
  ![Complex.mk (x 0-a) (x 1-a), ((a * x 0 * x 1 : ℝ) : ℂ), 0]

theorem polynomialVector_last (x : Param 2) : polynomialVector x 2 = 0 := rfl

theorem polynomialVector_ne (x : Param 2) : polynomialVector x ≠ 0 := by
  intro h
  let a := 1 - x 0 - x 1
  have he : Complex.mk (x 0-a) (x 1-a) = 0 := congrFun h 0
  have hr : x 0 - a = 0 := congrArg Complex.re he
  have hi : x 1 - a = 0 := congrArg Complex.im he
  have hp : (((a * x 0 * x 1 : ℝ) : ℂ)) = 0 := congrFun h 1
  have hx : x 0 = 1/3 := by dsimp [a] at hr hi; linarith
  have hy : x 1 = 1/3 := by dsimp [a] at hr hi; linarith
  norm_num [a, hx, hy] at hp

theorem polynomialVector_smooth (r : ℕ) : ContDiff ℝ r polynomialVector := by
  have castReal (f : Param 2 → ℝ) (hf : ContDiff ℝ r f) :
      ContDiff ℝ r (fun x => (f x : ℂ)) := Complex.ofRealCLM.contDiff.comp hf
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · have mk (a b : ℝ) : Complex.mk a b = (a : ℂ) + (b : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    change ContDiff ℝ _ (fun x : Param 2 => Complex.mk _ _)
    simp_rw [mk]
    exact (castReal _ (by fun_prop)).add ((castReal _ (by fun_prop)).mul contDiff_const)
  · change ContDiff ℝ _ (fun x : Param 2 => (((1-x 0-x 1)*x 0*x 1 : ℝ) : ℂ))
    exact castReal _ (by fun_prop)
  · exact contDiff_const

/-- Projectivization preserves smoothness for a globally nonzero smooth lift. -/
theorem contDiff_projPt_comp {k n : ℕ} (v : Param k → Fin (n+1) → ℂ) (r : ℕ)
    (hv : ContDiff ℝ r v) (h0 : ∀ x, v x ≠ 0) :
    ContDiff ℝ r (fun x => projPt (v x)) := by
  have hc (i : Fin (n+1)) := contDiff_pi.mp hv i
  have hstar (i : Fin (n+1)) : ContDiff ℝ r (fun x => star (v x i)) :=
    Complex.conjCLE.toContinuousLinearMap.contDiff.comp (hc i)
  have hd : ContDiff ℝ r (fun x => ∑ i, v x i * star (v x i)) :=
    ContDiff.sum (fun i _ => (hc i).mul (hstar i))
  apply contDiff_pi.mpr
  intro ij
  simp only [projPt, div_eq_mul_inv]
  exact ((hc ij.1).mul (hstar ij.2)).mul (hd.fun_inv (fun x => projPt_den_ne_zero (h0 x)))

private def affine (t : BarySimplex 2) : Param 2 := fun i => t.val i.succ

private theorem affine_continuous : Continuous affine :=
  continuous_pi fun i => (continuous_apply i.succ).comp continuous_subtype_val

private theorem polynomialVector_affine (t : BarySimplex 2) :
    polynomialVector (affine t) = ![boundaryCoordinate t, ((t.val 0*t.val 1*t.val 2 : ℝ) : ℂ), 0] := by
  have h : 1 - t.val 1 - t.val 2 = t.val 0 := by linarith [triangle_sum t]
  change ![Complex.mk (t.val 1 - (1 - t.val 1 - t.val 2)) (t.val 2 - (1 - t.val 1 - t.val 2)),
    (((1-t.val 1-t.val 2)*t.val 1*t.val 2 : ℝ) : ℂ),0] = _
  rw [h]
  rfl

def triangle : Simplex 2 (HSpace 2) :=
  ⟨fun t => projPt (polynomialVector (affine t)), (contDiff_projPt_comp _ 1
    (polynomialVector_smooth 1) polynomialVector_ne).continuous.comp affine_continuous⟩

theorem triangle_eq_projector (u : BarySimplex 2) :
    triangle u = projPt (polynomialVector (fun i => u.val i.succ)) := rfl

theorem triangle_smooth : IsSmoothSimplex triangle :=
  ⟨_, fun r => contDiff_projPt_comp _ r (polynomialVector_smooth _) polynomialVector_ne, fun _ => rfl⟩

theorem triangle_supported (t : BarySimplex 2) : triangle t ∈ planeCoordinates {0,1} := by
  refine ⟨_,polynomialVector_ne (affine t),rfl,?_⟩
  intro i hi
  fin_cases i <;> simp_all [polynomialVector_last]

private theorem vector_face (i : Fin 3) (t : BarySimplex 1) :
    polynomialVector (affine (_root_.stdSimplex.map i.succAbove t)) =
      simplexFace boundaryCoordinate i t • (![1,0,0] : Fin 3 → ℂ) := by
  let u := _root_.stdSimplex.map i.succAbove t
  have hi : u.val i = 0 := by
    change (FunOnFinite.linearMap ℝ ℝ i.succAbove t.val) i = 0
    simp [FunOnFinite.linearMap_apply_apply, Fin.succAbove_ne]
  have hz : u.val 0 * u.val 1 * u.val 2 = 0 := by
    fin_cases i <;> simp_all
  change polynomialVector (affine u) = boundaryCoordinate u • _
  rw [polynomialVector_affine, hz]
  funext j
  fin_cases j <;> simp

theorem triangle_face (i : Fin 3) : simplexFace triangle i = ContinuousMap.const _ infinityPoint := by
  ext t : 1
  change projPt (polynomialVector (affine (_root_.stdSimplex.map i.succAbove t))) = _
  rw [vector_face]
  apply projector_scale_invariant
  intro h
  exact polynomialVector_ne _ (by simpa [h] using vector_face i t)

def cycle : twoCycles (planeCoordinates {0,1}) :=
  ⟨unitChain triangle - unitChain (ContinuousMap.const _ infinityPoint),
    (chainsIn _ 2).sub_mem (unitChain_in _ triangle_supported) (unitChain_in _ fun _ => infinityPoint_mem_line),
    by
      change boundary 1 (unitChain _ - unitChain _) = 0
      rw [map_sub, unit_boundary2, unit_boundary2]
      simp only [triangle_face]
      exact sub_self _⟩

theorem cycle_chain : cycle.val = unitChain triangle - unitChain (ContinuousMap.const _ infinityPoint) := rfl

theorem cycle_smooth : IsSmoothChain cycle.val := by
  classical
  intro s hs
  by_cases h : s = triangle
  · exact h ▸ triangle_smooth
  by_cases h' : s = ContinuousMap.const _ infinityPoint
  · subst s
    exact ⟨fun _ => infinityPoint, fun _ => contDiff_const, fun _ => rfl⟩
  simp [cycle_chain, unitChain, Ne.symm h, Ne.symm h'] at hs

private def triangleFrame : SimplexFrame triangle :=
  ⟨⟨fun t => polynomialVector (affine t), (polynomialVector_smooth 1).continuous.comp affine_continuous⟩,
    fun _ => polynomialVector_ne _, fun _ => rfl⟩

private def poleFrame {k : ℕ} {s : Simplex k (HSpace 2)} (h : s = ContinuousMap.const _ infinityPoint) :
    SimplexFrame s := ⟨ContinuousMap.const _ ![1,0,0],
      fun _ h => one_ne_zero (congrFun h 0), fun t => by rw [h]; rfl⟩

private theorem edge_ratio (i : Fin 3) :
    frameRatio (triangleFrame.pull i.succAbove) (poleFrame (triangle_face i)) =
      simplexFace boundaryCoordinate i := by
  ext t
  exact frameRatio_of_smul _ _ _ _ (vector_face i t)

theorem cycle_chern (F : FrameSystem projectorPlane) : chainValue (chernCochain F) cycle.val = 1 := by
  let c : Simplex 2 (HSpace 2) := ContinuousMap.const _ infinityPoint
  let v : SimplexFrame c := poleFrame rfl
  let e (i : Fin 3) := poleFrame (triangle_face i)
  have hs : Supported projectorPlane triangle := fun t => planeCoordinates_subset _ (triangle_supported t)
  have hc : Supported projectorPlane c := fun _ => planeCoordinates_subset _ infinityPoint_mem_line
  let d := edgeValue F (face_supported hc 0) (v.pull (0 : Fin 3).succAbove)
  have correction (i : Fin 3) : logIncrement (frameRatio (e i) (F _ (face_supported hs i))) = d := by
    apply edgeValue_congr
    · exact triangle_face i
    · rfl
  have htri : triangleValue triangleFrame e = OMA.Chern.period := by
    have h (i : Fin 3) := congrArg logIncrement (edge_ratio i)
    exact (congrArg₂ (· + ·) (congrArg₂ (· - ·) (h 0) (h 1)) (h 2)).trans line_boundary_winding
  have hconst : triangleValue v (fun i => F _ (face_supported hc i)) = d := by
    change d - d + d = d
    abel
  change chainValue (chernCochain F) (unitChain triangle - unitChain c) = 1
  rw [map_sub]
  simp only [unitChain,chainValue_single,one_mul]
  rw [chernCochain_eq F hs triangleFrame, chernCochain_eq F hc v, hconst,
    triangleValue_change_edges triangleFrame e _, htri, correction, correction, correction]
  simp [periodCoefficient_period]

theorem cycle_degree : chainValue hyperplaneCochain cycle.val = 1 := cycle_chern planeFrameSystem

end
end OMA.FermatFourfold.SmoothLine
