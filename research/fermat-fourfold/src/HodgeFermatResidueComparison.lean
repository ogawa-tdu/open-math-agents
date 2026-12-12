import HodgeFermatResiduePeriod
import Mathlib.Analysis.Calculus.FDeriv.ContinuousAlternatingMap

/-! # The double-pole residue for a moving transverse direction

On the Fermat cone, move the lift `z` along the complex line `z + t w`.
The tangents to this family are `v + t dv`. Cauchy's derivative formula
in the normal coordinate records both the derivative of the numerator and
the quadratic term of the defining equation.
-/
namespace OMA.FermatFourfold.Pham.MovingResidue
noncomputable section
set_option maxRecDepth 4096

abbrev Vector := Fin 6 → ℂ
abbrev Frame := Fin 4 → Vector

private def volume : Vector [⋀^Fin 6]→L[ℂ] ℂ := by
  have h : Continuous (Matrix.det : Matrix (Fin 6) (Fin 6) ℂ → ℂ) := by fun_prop
  exact { Matrix.detRowAlternating with cont := h }

private theorem volume_apply (v : Fin 6 → Vector) : volume v = Matrix.det v := rfl

def contraction (z w : Vector) : Vector [⋀^Fin 4]→L[ℂ] ℂ := (volume.curryLeft z).curryLeft w

theorem contraction_apply (z w : Vector) (v : Frame) :
    contraction z w v = Matrix.det (Matrix.vecCons z (Matrix.vecCons w v)) := by
  rw [contraction, ContinuousAlternatingMap.curryLeft_apply_apply,
    ContinuousAlternatingMap.curryLeft_apply_apply]
  exact volume_apply _

private theorem contraction_shift (z w : Vector) (t : ℂ) :
    contraction (z + t • w) w = contraction z w := by
  simp [contraction,ContinuousAlternatingMap.curryLeft_add,ContinuousAlternatingMap.curryLeft_smul]

def first (z w : Vector) : ℂ := ∑ i, z i ^ 2 * w i
def second (z w : Vector) : ℂ := ∑ i, z i * w i ^ 2

def factor (z w : Vector) (t : ℂ) : ℂ :=
  3 + 3 * second z w * t + fermatValue w * t ^ 2

theorem value_shift (z w : Vector) (hz : fermatValue z = 0) (hw : first z w = 1) (t : ℂ) :
    fermatValue (z + t • w) = t * factor z w t := by
  have h : fermatValue (z + t • w) =
      fermatValue z + 3*t*first z w + 3*t^2*second z w + t^3*fermatValue w := by
    unfold fermatValue first second
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [h,hz,hw,factor]
  ring

def normalNumerator (z w : Vector) (v dv : Frame) (t : ℂ) :=
  contraction z w (fun i => v i + t • dv i)

private theorem rows_deriv (v dv : Frame) (i : Fin 4) (t : ℂ) :
    HasDerivAt (fun s : ℂ => v i + s • dv i) (dv i) t := by
  simpa using (((hasDerivAt_id t).smul_const (dv i)).const_add (v i))

private theorem numerator_differentiable (z w : Vector) (v dv : Frame) :
    Differentiable ℂ (normalNumerator z w v dv) := by
  intro t
  exact (differentiableAt_const (contraction z w)).continuousAlternatingMap_apply
    (g := fun i s => v i + s • dv i) (fun i => (rows_deriv v dv i t).differentiableAt)

theorem numerator_deriv (z w : Vector) (v dv : Frame) :
    deriv (normalNumerator z w v dv) 0 =
      ∑ i, contraction z w (Function.update v i (dv i)) := by
  change fderiv ℂ (fun t : ℂ => contraction z w (fun i => v i + t • dv i)) 0 1 = _
  rw [fderiv_continuousAlternatingMap_apply_apply
    (f := fun _ : ℂ => contraction z w) (g := fun i s => v i + s • dv i)
    (differentiableAt_const _) (fun i => (rows_deriv v dv i 0).differentiableAt)]
  rw [show fderiv ℂ (fun _ : ℂ => contraction z w) 0 = 0 from
    (hasFDerivAt_const (contraction z w) (0 : ℂ)).fderiv]
  simp only [zero_apply,zero_smul,add_zero]
  rw [show (0 : Vector [⋀^Fin 4]→L[ℂ] ℂ) v = 0 from rfl,zero_add]
  apply Finset.sum_congr rfl
  intro i _
  rw [show fderiv ℂ (fun s : ℂ => v i + s • dv i) 0 1 = dv i from (rows_deriv v dv i 0).deriv]

/-- The first variation from the moving tangent lifts and the correction
from the cubic's quadratic normal coefficient. -/
def coefficient (z w : Vector) (v dv : Frame) : ℂ :=
  ((∑ i, contraction z w (Function.update v i (dv i))) -
      2 * second z w * contraction z w v) / 9

private theorem factor_deriv (z w : Vector) :
    HasDerivAt (factor z w) (3 * second z w) 0 := by
  have h := ((hasDerivAt_const (0 : ℂ) (3 : ℂ)).add
    ((hasDerivAt_id (0 : ℂ)).const_mul (3 * second z w))).add
    (((hasDerivAt_id (0 : ℂ)).pow 2).const_mul (fermatValue w))
  change HasDerivAt (fun x : ℂ => 3 + 3 * second z w * x + fermatValue w * x ^ 2) _ _ at h
  change HasDerivAt (fun x : ℂ => 3 + 3 * second z w * x + fermatValue w * x ^ 2) _ _
  simpa [id] using h

private theorem factor_differentiable (z w : Vector) : Differentiable ℂ (factor z w) := by
  unfold factor
  fun_prop

private theorem regular_deriv (z w : Vector) (v dv : Frame) :
    deriv (fun t => normalNumerator z w v dv t / factor z w t ^ 2) 0 =
      coefficient z w v dv := by
  have h := ((numerator_differentiable z w v dv 0).hasDerivAt).div ((factor_deriv z w).pow 2)
    (by norm_num [factor] : factor z w 0 ^ 2 ≠ 0)
  change HasDerivAt (fun t => normalNumerator z w v dv t / factor z w t ^ 2) _ 0 at h
  rw [h.deriv,numerator_deriv]
  simp [factor,normalNumerator,coefficient,Pi.pow_apply]
  ring

/-- A positive-radius disk about the hypersurface contains no further pole. -/
theorem exists_pole_free_radius (z w : Vector) :
    ∃ R : ℝ, 0 < R ∧ ∀ t ∈ Metric.closedBall (0 : ℂ) R, factor z w t ≠ 0 := by
  have hopen := isOpen_ne_fun (factor_differentiable z w).continuous
    (continuous_const : Continuous (fun _ : ℂ => (0 : ℂ)))
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds (by simp [factor] : factor z w 0 ≠ 0))
  refine ⟨r/2,half_pos hr,fun t ht => hb ?_⟩
  exact Metric.closedBall_subset_ball (half_lt_self hr) ht

theorem meridian_integral (z w : Vector) (v dv : Frame) (hz : fermatValue z = 0)
    (hw : first z w = 1) {R : ℝ} (hr : 0 < R)
    (hp : ∀ t ∈ Metric.closedBall (0 : ℂ) R, factor z w t ≠ 0) :
    (circleIntegral (fun t : ℂ => doublePole (z + t • w)
      (Matrix.vecCons w (fun i => v i + t • dv i))) 0 R) / (2 * Real.pi * Complex.I) =
      coefficient z w v dv := by
  let g := fun t : ℂ => normalNumerator z w v dv t / factor z w t ^ 2
  have hg : DifferentiableOn ℂ g (Metric.closedBall 0 R) :=
    (numerator_differentiable z w v dv).differentiableOn.div
      ((factor_differentiable z w).pow 2).differentiableOn (fun t ht => pow_ne_zero _ (hp t ht))
  have he : (fun t : ℂ => doublePole (z + t • w) (Matrix.vecCons w (fun i => v i + t • dv i))) =
      (fun t : ℂ => (1 / (t - 0)^2) • g t) := by
    funext t
    rw [doublePole,← contraction_apply,contraction_shift,value_shift z w hz hw]
    simp only [g,normalNumerator,sub_zero,smul_eq_mul,div_eq_mul_inv,mul_pow,mul_inv_rev]
    ring
  rw [he,DifferentiableOn.deriv_eq_smul_circleIntegral hr hg,smul_eq_mul,
    mul_div_cancel_left₀ _ Complex.two_pi_I_ne_zero]
  exact regular_deriv z w v dv

end
end OMA.FermatFourfold.Pham.MovingResidue
