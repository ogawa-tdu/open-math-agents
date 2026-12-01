import HodgeFourfold
import Mathlib.Analysis.Calculus.DifferentialForm.Basic

/-! # The two components of the differential of a (3,0) form

On an open chart, differentiating the rotation law produces one real-linear
dependence on the scalar. Its complex-linear and antilinear parts can be
read off at the two scalars 1 and i. -/
namespace OMA.FermatFourfold.Pham.PotentialRotation
open OMA.S_wp_hodge_conjecture Filter
open scoped Topology
noncomputable section
variable {k : ℕ} {U : Set (HChartSpace k)} {B : AmbientForm (HChartSpace k) 3} {x : HChartSpace k}

private theorem split_real_linear (D : ℂ →L[ℝ] ℂ) (a : ℂ) :
    a^3 * D a = a^4 * ((D 1 + Complex.I^3 * D Complex.I) / 2) +
      a^3 * star a * ((D 1 - Complex.I^3 * D Complex.I) / 2) := by
  have ha : a = a.re • (1 : ℂ) + a.im • Complex.I := by
    simpa only [Complex.real_smul,mul_one] using (Complex.re_add_im a).symm
  have hd : D a = (a.re : ℂ) * D 1 + (a.im : ℂ) * D Complex.I := by
    calc
      _ = D (a.re • (1 : ℂ) + a.im • Complex.I) := congrArg D ha
      _ = _ := by
        rw [map_add,D.map_smul a.re (1 : ℂ),D.map_smul a.im Complex.I]
        rfl
  have hre : (a + star a) / 2 = (a.re : ℂ) := by
    apply Complex.ext <;> simp [Complex.add_re,Complex.add_im]
  have him : (a - star a) / 2 * -Complex.I = (a.im : ℂ) := by
    apply Complex.ext <;> simp [Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im]
  have hI : Complex.I^3 = -Complex.I := by rw [pow_succ,Complex.I_sq,neg_one_mul]
  rw [hI,hd,← hre,← him]
  ring

theorem extDeriv_rotation (hU : IsOpen U) (hx : x ∈ U) (hB : DifferentiableAt ℝ B x)
    (hrot : ∀ y ∈ U, ∀ (a : ℂ) (v : Fin 3 → HChartSpace k), B y (fun j => a • v j) = a^3 * B y v)
    (a : ℂ) (v : Fin 4 → HChartSpace k) :
    extDeriv B x (fun j => a • v j) =
      a^4 * ((extDeriv B x v + extDeriv B x (fun j => Complex.I • v j)) / 2) +
      a^3 * star a * ((extDeriv B x v - extDeriv B x (fun j => Complex.I • v j)) / 2) := by
  let eval (i : Fin 4) (y : HChartSpace k) := B y (i.removeNth v)
  let line (i : Fin 4) : ℂ →L[ℝ] HChartSpace k :=
    ((ContinuousLinearMap.id ℂ ℂ).smulRight (v i)).restrictScalars ℝ
  let D : ℂ →L[ℝ] ℂ := ∑ i : Fin 4, (-1 : ℤ)^i.val • (fderiv ℝ (eval i) x).comp (line i)
  have eqn (c : ℂ) : extDeriv B x (fun j => c • v j) = c^3 * D c := by
    rw [extDeriv_apply hB]
    simp only [D,sum_apply,smul_apply,ContinuousLinearMap.comp_apply,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hdiff : DifferentiableAt ℝ (eval i) x :=
      hB.continuousAlternatingMap_apply_const _
    have he : (fun y => B y (i.removeNth (fun j => c • v j))) =ᶠ[𝓝 x]
        fun y => c^3 * eval i y := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact hrot y hy c (i.removeNth v)
    rw [he.fderiv_eq]
    have hd := (hdiff.hasFDerivAt.const_mul (c^3)).fderiv
    rw [hd]
    change (-1 : ℤ)^i.val • (c^3 * fderiv ℝ (eval i) x (c • v i)) =
      c^3 * ((-1 : ℤ)^i.val • fderiv ℝ (eval i) x (c • v i))
    simp only [zsmul_eq_mul]
    ring
  have h₁ : extDeriv B x v = D 1 := by simpa using eqn 1
  rw [eqn,eqn Complex.I,h₁]
  exact split_real_linear D a

theorem extDeriv_rotation_sub (hU : IsOpen U) (hx : x ∈ U) (hB : DifferentiableAt ℝ B x)
    (hrot : ∀ y ∈ U, ∀ (a : ℂ) (v : Fin 3 → HChartSpace k), B y (fun j => a • v j) = a^3 * B y v)
    (a : ℂ) (v : Fin 4 → HChartSpace k) :
    extDeriv B x (fun j => a • v j) - a^3 * star a * extDeriv B x v =
      (a^4 - a^3 * star a) * ((extDeriv B x v + extDeriv B x (fun j => Complex.I • v j))/2) := by
  rw [extDeriv_rotation hU hx hB hrot a v]
  ring

end
end OMA.FermatFourfold.Pham.PotentialRotation
