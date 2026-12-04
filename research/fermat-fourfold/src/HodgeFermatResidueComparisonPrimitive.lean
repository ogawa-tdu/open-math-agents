import HodgeFermatResidueComparisonExact
import HodgeFermatResidueComparison

/-! # The explicit three-form for affine normal variation -/
namespace OMA.FermatFourfold.Pham.AffineTransgression
noncomputable section
set_option maxRecDepth 4096

private def volume : V [⋀^Fin 5]→L[ℂ] ℂ := by
  have h : Continuous (Matrix.det : Matrix (Fin 5) (Fin 5) ℂ → ℂ) := by fun_prop
  exact { Matrix.detRowAlternating with cont := h }

private theorem volume_apply (m : Fin 5 → V) : volume m = Matrix.det m := rfl

private abbrev topForm (y : V) := (volume.restrictScalars ℝ).curryLeft y

private theorem topForm_apply (y : V) (v : Tangents) : topForm y v = frameDet y v := by
  rw [topForm, ContinuousAlternatingMap.curryLeft_apply_apply]
  exact volume_apply _

private def twice : V →L[ℝ] V →L[ℝ] (V [⋀^Fin 3]→L[ℝ] ℂ) :=
  (ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := V) (F := ℂ) (n := 3)).toContinuousLinearMap.comp
    (volume.restrictScalars ℝ).curryLeft

private theorem twice_apply (y u : V) (v : Fin 3 → V) :
    twice y u v = frameDet y (Matrix.vecCons u v) := by
  change (topForm y).curryLeft u v = _
  rw [ContinuousAlternatingMap.curryLeft_apply_apply,topForm_apply]

/-- A real smooth three-form for every smooth difference of transverse vector fields. -/
def primitive (u : V → V) (y : V) : V [⋀^Fin 3]→L[ℝ] ℂ :=
  (1/9 : ℝ) • twice y (u y)

theorem primitive_apply (u : V → V) (y : V) (v : Fin 3 → V) :
    primitive u y v = frameDet y (Matrix.vecCons (u y) v) / 9 := by
  change ((1/9 : ℝ) : ℂ) * twice y (u y) v = _
  rw [twice_apply]
  push_cast
  ring

theorem primitive_smooth (u : V → V) {r : ℕ} (hu : ContDiff ℝ r u) :
    ContDiff ℝ r (primitive u) :=
  (twice.contDiff.clm_apply hu).const_smul _

private theorem move_slot (y w : V) (v : Tangents) (i : Fin 4) :
    (-1 : ℤ)^i.val • twice y w (i.removeNth v) = frameDet y (Function.update v i w) := by
  rw [twice_apply,← topForm_apply,← topForm_apply,← Fin.insertNth_removeNth]
  exact ((topForm y).toAlternatingMap.map_insertNth i w (i.removeNth v)).symm

private theorem differential (u : V → V) (y : V) (hu : DifferentiableAt ℝ u y)
    (b : V) (hy : pair b y = 1) (hut : pair b (u y) = 0)
    (v : Tangents) (hv : ∀ j, pair b (v j) = 0) :
    extDeriv (primitive u) y v =
      (∑ i, frameDet y (Function.update v i (fderiv ℝ u y (v i)))) / 9 := by
  let f := fun x : V => twice x (u x)
  have hd := twice.hasFDerivAt.clm_apply hu.hasFDerivAt
  have hdiff : DifferentiableAt ℝ f y := hd.differentiableAt
  have hzero (i : Fin 4) : twice (v i) (u y) (i.removeNth v) = 0 := by
    rw [twice_apply, frame_normal b y (v i) _ hy (fun j => by
      cases j using Fin.cases with
      | zero => exact hut
      | succ k => exact hv _),hv,zero_mul]
  have he : extDeriv f y v = ∑ i, frameDet y (Function.update v i (fderiv ℝ u y (v i))) := by
    rw [extDeriv_apply hdiff]
    apply Finset.sum_congr rfl
    intro i _
    rw [fderiv_continuousAlternatingMap_apply_const_apply hdiff]
    change (-1 : ℤ)^i.val • ((fderiv ℝ (fun x => twice x (u x)) y (v i)) (i.removeNth v)) = _
    rw [hd.fderiv]
    change (-1 : ℤ)^i.val • (twice y (fderiv ℝ u y (v i)) (i.removeNth v) +
      twice (v i) (u y) (i.removeNth v)) = _
    rw [hzero,add_zero,move_slot]
  change extDeriv (fun x => (1/9 : ℝ) • f x) y v = _
  rw [show extDeriv (fun x => (1/9 : ℝ) • f x) y = (1/9 : ℝ) • extDeriv f y from
    extDeriv_fun_smul (1/9 : ℝ) f]
  change ((1/9 : ℝ) : ℂ) * extDeriv f y v = _
  rw [he]
  push_cast
  ring

def cubicNormal (y : V) : V := fun i => y i ^ 2
def mixedNormal (y u : V) : V := fun i => y i * u i
def quadraticNormal (y w : V) := ∑ i, y i * w i^2

/-- Coefficient of the double-pole contour in the fixed last-coordinate chart. -/
def affineCoefficient (y w : V) (v dw : Tangents) :=
  ((∑ i, frameDet w (Function.update v i (dw i))) - 2 * quadraticNormal y w * frameDet w v) / 9

private theorem head_add (y u : V) (v : Tangents) :
    frameDet (y+u) v = frameDet y v + frameDet u v := by
  simp only [← topForm_apply,topForm,map_add]
  rfl

private theorem tail_add (y a b : V) (v : Tangents) (i : Fin 4) :
    frameDet y (Function.update v i (a+b)) =
      frameDet y (Function.update v i a) + frameDet y (Function.update v i b) := by
  simp only [← topForm_apply]
  exact (topForm y).toAlternatingMap.map_update_add v i a b

private theorem quadratic_shift (y u : V) (hy : pair (cubicNormal y) y = 1)
    (hu : pair (cubicNormal y) u = 0) :
    quadraticNormal y (y+u) = 1 + pair (mixedNormal y u) u := by
  have h : quadraticNormal y (y+u) =
      pair (cubicNormal y) y + 2*pair (cubicNormal y) u + pair (mixedNormal y u) u := by
    unfold quadraticNormal pair cubicNormal mixedNormal
    simp only [Pi.add_apply,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [h,hy,hu]
  ring

/-- Change of transverse vector from the affine Euler vector to `y+u`.
The conditions express that `u` is tangent to the level and remains tangent
to first order in the four given directions. -/
theorem coefficient_eq_radial_add_extDeriv (u : V → V) (y : V) (v : Tangents)
    (hu : DifferentiableAt ℝ u y) (hy : pair (cubicNormal y) y = 1)
    (hut : pair (cubicNormal y) (u y) = 0) (hv : ∀ i, pair (cubicNormal y) (v i) = 0)
    (hd : ∀ i, pair (cubicNormal y) (fderiv ℝ u y (v i)) = -2 * pair (mixedNormal y (u y)) (v i)) :
    affineCoefficient y (y+u y) v (fun i => v i + fderiv ℝ u y (v i)) =
      (2/9 : ℂ) * frameDet y v + extDeriv (primitive u) y v := by
  let du : Tangents := fun i => fderiv ℝ u y (v i)
  have h0 : frameDet (u y) v = 0 := by rw [frame_normal (cubicNormal y) y _ v hy hv,hut,zero_mul]
  have hnorm := normal_update_sum (cubicNormal y) (mixedNormal y (u y)) y (u y) v du hy hut hv hd
  have he (i : Fin 4) : frameDet (y+u y) (Function.update v i (v i + du i)) =
      frameDet y v + frameDet y (Function.update v i (du i)) + frameDet (u y) (Function.update v i (du i)) := by
    rw [tail_add,Function.update_eq_self,head_add,h0,add_zero,head_add]
    ring
  change affineCoefficient y (y+u y) v (fun i => v i + du i) = _
  rw [affineCoefficient,quadratic_shift y (u y) hy hut,head_add,h0,add_zero,
    differential u y hu (cubicNormal y) hy hut v hv]
  simp_rw [he,Finset.sum_add_distrib]
  rw [hnorm]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  change _ = _ + (∑ i, frameDet y (Function.update v i (du i))) / 9
  ring

end
end OMA.FermatFourfold.Pham.AffineTransgression
