import HodgeFermatResidueReduction

/-! # A closed scalar multiple of a nonzero constant holomorphic four-form

Contraction of the five-form d(f Ω) against a variable first vector and
a fixed frame gives the complex linearity of the real derivative of f.
-/
namespace OMA.FermatFourfold.Pham.TopCoefficient
open ContinuousAlternatingMap
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
private theorem remove_cons (w : E) (v : Fin 4 → E) (i : Fin 4) :
    i.succ.removeNth (α := fun _ => E) (Fin.cons w v) = Fin.cons w (i.removeNth v) := by
  funext j
  induction j using Fin.cases with
  | zero => simp [Fin.removeNth]
  | succ j => simp [Fin.removeNth]

private theorem contraction {f : E → ℂ} {x : E} (hf : DifferentiableAt ℝ f x)
    (Ω : E [⋀^Fin 4]→L[ℂ] ℂ) (v : Fin 4 → E)
    (h : extDeriv (fun t => f t • Ω.restrictScalars ℝ) x = 0) (w : E) :
    fderiv ℝ f x w * Ω v = ∑ i : Fin 4, (-1 : ℂ)^i.val *
      fderiv ℝ f x (v i) * Ω (Fin.cons w (i.removeNth v)) := by
  have e := congrArg (fun A : E [⋀^Fin 5]→L[ℝ] ℂ => A (Fin.cons w v)) h
  change extDeriv (fun t => f t • Ω.restrictScalars ℝ) x (Fin.cons w v) = 0 at e
  rw [extDeriv,(hf.hasFDerivAt.smul_const (Ω.restrictScalars ℝ)).fderiv,
    alternatizeUncurryFin_apply,Fin.sum_univ_succ] at e
  simp only [Fin.val_zero,pow_zero,one_smul,Fin.cons_zero,Fin.cons_succ,
    ContinuousLinearMap.smulRight_apply,coe_smul,Pi.smul_apply,smul_eq_mul,
    ContinuousAlternatingMap.coe_restrictScalars,Fin.removeNth_zero,Fin.tail_cons,
    Fin.val_succ,pow_succ,remove_cons,zsmul_eq_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,
    mul_neg_one,neg_mul,← mul_assoc,Finset.sum_neg_distrib] at e
  exact sub_eq_zero.mp (by simpa only [sub_eq_add_neg] using e)

/-- This pointwise statement applies to arbitrary complex normed spaces and
every constant four-form with a frame of nonzero volume. -/
theorem differentiableAt_of_closed {f : E → ℂ} {x : E} (hf : DifferentiableAt ℝ f x)
    (Ω : E [⋀^Fin 4]→L[ℂ] ℂ) (v : Fin 4 → E) (hv : Ω v ≠ 0)
    (h : extDeriv (fun t => f t • Ω.restrictScalars ℝ) x = 0) :
    DifferentiableAt ℂ f x := by
  have hs (a : ℂ) (w : E) (u : Fin 3 → E) : Ω (Fin.cons (a • w) u) = a * Ω (Fin.cons w u) := by
    change (Ω.curryLeft (a • w)) u = a * (Ω.curryLeft w) u
    rw [map_smul]
    rfl
  let D := fderiv ℝ f x
  have hc (a : ℂ) (w : E) : D (a • w) = a * D w := by
    apply mul_right_cancel₀ hv
    dsimp only [D]
    rw [contraction hf Ω v h, mul_assoc,contraction hf Ω v h,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hs]
    ring
  let L : E →L[ℂ] ℂ := {
    toFun := D
    map_add' := D.map_add
    map_smul' := hc
    cont := D.continuous }
  exact (hasFDerivAt_of_restrictScalars ℝ hf.hasFDerivAt (show L.restrictScalars ℝ = D by ext; rfl)).differentiableAt

def volume : (Fin 4 → ℂ) [⋀^Fin 4]→L[ℂ] ℂ := by
  have hc : Continuous (Matrix.det : Matrix (Fin 4) (Fin 4) ℂ → ℂ) := by fun_prop
  exact { Matrix.detRowAlternating with cont := hc }

@[simp] theorem volume_apply (v : Fin 4 → Fin 4 → ℂ) : volume v = Matrix.det v := rfl

theorem differentiableAt_of_volume_closed {f : (Fin 4 → ℂ) → ℂ} {x : Fin 4 → ℂ}
    (hf : DifferentiableAt ℝ f x) (h : extDeriv (fun t => f t • volume.restrictScalars ℝ) x = 0) :
    DifferentiableAt ℂ f x :=
  differentiableAt_of_closed hf volume (1 : Matrix (Fin 4) (Fin 4) ℂ)
    (by change (1 : Matrix (Fin 4) (Fin 4) ℂ).det ≠ 0; simp) h

end
end OMA.FermatFourfold.Pham.TopCoefficient
