import HodgeFermatKoppelmanCofactor
import HodgeFermatKoppelmanLiftTransition
import HodgeFermatResidueAdjunctionFrame

/-! The homogeneous adjunction frame expressed in the local Fermat graph.
Its change of lift and its affine pivot sign are both kept explicitly. -/
namespace OMA.FermatFourfold.Pham.KoppelmanLeray
open ResidueCharts Martinelli CanonicalVanishing ResidueCech
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 900000

def sourceFrame (A : ProjectiveChart) (a : V) (v : Fin 4 → V) : ℂ :=
  frame (A.lift a) (normal A a) (fun i => fderiv ℂ A.lift a (v i))

private theorem three_gradient (w v : GlobalResidue.V) :
    fderiv ℂ fermatValue w v = 3 * gradient w v := by
  rw [← Hefer.diagonal_derivative]
  simp only [_root_.smul_apply, smul_eq_mul, Hefer.oneForm_apply, ← mul_assoc,
    mul_inv_cancel₀ Hefer.normalization_ne, one_mul, gradient_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold Hefer.numerator
  ring

private theorem source_gradient (A : ProjectiveChart) {a : V} (ha : a ∈ A.target) :
    gradient (A.lift a) (normal A a) = (3:ℂ)⁻¹ := by
  have he := Hefer.Projective.weightedHefer_diagonal (A.hol.2.2 a ha).1
    (chart_lift_zero A ha) (normal A a)
  rw [hefer_normal A ha, three_gradient] at he
  linear_combination -he / 3

private theorem source_tangent (A : ProjectiveChart) {a : V} (ha : a ∈ A.target) (v : V) :
    gradient (A.lift a) (fderiv ℂ A.lift a v) = 0 := by
  have he := Hefer.Projective.weightedHefer_diagonal (A.hol.2.2 a ha).1
    (chart_lift_zero A ha) (fderiv ℂ A.lift a v)
  rw [hefer_graph_tangent A ha, mul_zero, three_gradient] at he
  linear_combination -he / 3

private theorem frame_normal_equal {w n n' : GlobalResidue.V} {v : Fin 4 → GlobalResidue.V}
    (hw : w ≠ 0) (hF : fermatValue w = 0) (hn : gradient w n = gradient w n')
    (hv : ∀ i, gradient w (v i) = 0) : frame w n v = frame w n' v := by
  have he : frame w (n-n') v = 0 := by
    rw [frame_eq_det]
    apply tangent_det_zero hw
    intro i
    refine Fin.cases (radial_tangent w hF) (fun j => Fin.cases ?_ (fun k => hv k) j) i
    change gradient w (n-n') = 0
    rw [map_sub,hn,sub_self]
  simpa only [frame,map_sub,ContinuousAlternatingMap.sub_apply,sub_eq_zero] using he

/-- The actual chart derivative includes a radial summand, annihilated by
the leading radial row of the homogeneous adjunction determinant. -/
theorem sourceFrame_transition (A C : ProjectiveChart) {a : V}
    (ha : a ∈ (A.transition C).source) (v : Fin 4 → V) :
    sourceFrame C (A.transition C a) (fun i => fderiv ℂ (A.transition C) a (v i)) =
      (A.liftScale C a)^3 * sourceFrame A a v := by
  let c := A.liftScale C a
  let w := A.lift a
  let V₁ (i : Fin 4) := fderiv ℂ A.lift a (v i)
  let d (i : Fin 4) := fderiv ℂ (A.liftScale C) a (v i)
  let T := A.transition C
  have hc : c ≠ 0 := inv_ne_zero (A.transition_pivot_ne C ha)
  have hC : T a ∈ C.target := (T.map_source ha).1
  have hrad : (fun i => c • V₁ i + d i • w) =
      fun i => c • V₁ i + (d i / c) • (c • w) := by
    funext i
    rw [smul_smul, div_mul_cancel₀ _ hc]
  have hn : gradient (c • w) (normal C (T a)) = gradient (c • w) ((c^2)⁻¹ • normal A a) := by
    rw [gradient_scale, mul_inv_cancel₀ (pow_ne_zero _ hc), one_mul]
    change gradient (A.liftScale C a • A.lift a) _ = _
    rw [← A.lift_transition C ha,source_gradient C hC,source_gradient A ha.1]
  have hF : fermatValue (c • w) = 0 := (A.lift_transition C ha) ▸ chart_lift_zero C hC
  have hv (i : Fin 4) : gradient (c • w) (c • V₁ i) = 0 := by
    rw [gradient_scale,source_tangent A ha.1,mul_zero]
  unfold sourceFrame
  simp_rw [A.lift_transition_deriv C ha]
  rw [A.lift_transition C ha]
  change frame (c • w) (normal C (T a)) (fun i => c • V₁ i + d i • w) = _
  rw [hrad,frame_radial_shift,frame_normal_equal (smul_ne_zero hc (A.hol.2.2 a ha.1).1) hF hn hv]
  exact frame_scale _ _ _ hc

def sourceBasisRows (i : Fin 4) : V := Pi.single i 1

attribute [local irreducible] GlobalResidue.volume

theorem sourceFrame_map_basis (A : ProjectiveChart) (a : V) (L : V →L[ℂ] V) :
    sourceFrame A a (fun i => L (sourceBasisRows i)) = L.det * sourceFrame A a sourceBasisRows := by
  let F := (((GlobalResidue.volume.curryLeft (A.lift a)).curryLeft (normal A a)).compContinuousLinearMap
    (fderiv ℂ A.lift a)).toAlternatingMap
  let e := Pi.basisFun ℂ (Fin 4)
  change F (L.toLinearMap ∘ sourceBasisRows) = L.det * F sourceBasisRows
  rw [F.eq_smul_basis_det e]
  simp only [AlternatingMap.smul_apply, smul_eq_mul, e.det_comp]
  change _ = LinearMap.det L.toLinearMap * _
  ring

theorem sourceFrame_pivot (A : ProjectiveChart) {a : V} (ha : a ∈ A.target) :
    Hefer.normalization * sourceFrame A a sourceBasisRows = (-1:ℂ)^A.pivot.val * residueFactor A a := by
  let M : Matrix (Fin 6) (Fin 6) ℂ := Matrix.vecCons (A.lift a)
    (Matrix.vecCons (normal A a) (fun i => fderiv ℂ A.lift a (sourceBasisRows i)))
  have hN : normal A a A.pivot = 0 := by
    simp [normal, Pi.single_eq_of_ne, Ne.symm (Fin.succAbove_ne _ _)]
  have hz (j : Fin 5) : M j.succ A.pivot = 0 := by
    induction j using Fin.cases with
    | zero => exact hN
    | succ i => exact graph_tangent_pivot A ha _
  have hM : M.det = (-1:ℂ)^A.pivot.val * (M.submatrix Fin.succ A.pivot.succAbove).det := by
    rw [Matrix.det_succ_column M A.pivot, Fin.sum_univ_succ]
    simp only [hz,mul_zero,zero_mul,Finset.sum_const_zero,add_zero,Fin.val_zero,zero_add]
    change _ * A.lift a A.pivot * _ = _
    simp [ProjectiveChart.lift,fill]
  have he : M.submatrix Fin.succ A.pivot.succAbove = Matrix.of (Fin.cons
      (fun j => normal A a (A.pivot.succAbove j)) (graphRows A a)) := by
    ext i j
    induction i using Fin.cases <;> rfl
  rw [sourceFrame, frame_eq_det, ← residueFactor_graph A ha]
  change _ * M.det = _
  rw [hM,he]
  ring

/-- The signed affine Leray coefficient transforms with the weight-three
adjunction frame and the ordinary holomorphic transition determinant. -/
theorem signedResidue_transition (A C : ProjectiveChart) {a : V} (ha : a ∈ (A.transition C).source) :
    (fderiv ℂ (A.transition C) a).det * ((-1:ℂ)^C.pivot.val * residueFactor C (A.transition C a)) =
      (A.liftScale C a)^3 * ((-1:ℂ)^A.pivot.val * residueFactor A a) := by
  rw [← sourceFrame_pivot A ha.1, ← sourceFrame_pivot C ((A.transition C).map_source ha).1]
  have hh := sourceFrame_transition A C ha sourceBasisRows
  rw [sourceFrame_map_basis] at hh
  linear_combination Hefer.normalization * hh

end
end OMA.FermatFourfold.Pham.KoppelmanLeray
