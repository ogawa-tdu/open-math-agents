import HodgeFermatResidueClosed

/-! # Removing one pole by an explicit primitive on a Fermat affine chart

For q = ∑ yᵢ³ − 1 and the coordinate volume ν, differentiating
ι_E ν/(3q) reduces ν/q² to (2/3)ν/q. Here E is the affine Euler field.
-/

namespace OMA.FermatFourfold.Pham.PoleReduction
open ContinuousAlternatingMap
noncomputable section

abbrev V := ChartVector
abbrev Form (n : ℕ) := V [⋀^Fin n]→L[ℂ] ℂ

def volume : Form 5 := by
  have hc : Continuous (Matrix.det : Matrix (Fin 5) (Fin 5) ℂ → ℂ) := by fun_prop
  exact { Matrix.detRowAlternating with cont := hc }

def q (y : V) : ℂ := (∑ i, y i ^ 3) - 1

/-- Laplace expansion of a covector times volume on six vectors in dimension five. -/
theorem covector_contraction (D : V →L[ℂ] ℂ) (a : V) (v : Fin 5 → V) :
    ∑ i : Fin 5, (-1 : ℂ)^i.val * D (v i) * volume (Fin.cons a (i.removeNth v)) =
      D a * volume v := by
  let A := alternatizeUncurryFin (D.smulRight volume)
  have hz : A (Fin.cons a v) = 0 := by
    apply A.toAlternatingMap.map_linearDependent
    intro h
    have hh := h.fintype_card_le_finrank
    simp at hh
  change alternatizeUncurryFin (D.smulRight volume) (Fin.cons a v) = 0 at hz
  rw [alternatizeUncurryFin_apply,Fin.sum_univ_succ] at hz
  simp only [Fin.val_zero,pow_zero,one_smul,Fin.cons_zero,Fin.cons_succ,
    ContinuousLinearMap.smulRight_apply,coe_smul,Pi.smul_apply,smul_eq_mul,
    Fin.removeNth_zero,Fin.tail_cons, Fin.val_succ,pow_succ] at hz
  have hr (i : Fin 5) : i.succ.removeNth (α := fun _ => V) (Fin.cons a v) =
      Fin.cons (α := fun _ => V) a (i.removeNth v) := by
    funext j
    induction j using Fin.cases with
    | zero => simp [Fin.removeNth]
    | succ j => simp [Fin.removeNth]
  simp only [hr] at hz
  simp only [zsmul_eq_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,mul_neg_one,
    neg_mul,← mul_assoc,Finset.sum_neg_distrib] at hz
  linear_combination -hz

set_option maxRecDepth 4096 in
theorem d_scaled_euler (g : V → ℂ) (y : V) (hg : DifferentiableAt ℂ g y) :
    extDeriv (fun z => g z • volume.curryLeft z) y =
      ((fderiv ℂ g y) y + 5 * g y) • volume := by
  rw [extDeriv, (hg.hasFDerivAt.fun_smul (volume.curryLeft.hasFDerivAt)).fderiv,
    alternatizeUncurryFin_add,alternatizeUncurryFin_smul,alternatizeUncurryFin_curryLeft]
  ext v
  simp only [ContinuousAlternatingMap.add_apply,coe_smul,Pi.smul_apply,smul_eq_mul,
    alternatizeUncurryFin_apply, ContinuousLinearMap.smulRight_apply,curryLeft_apply_apply,
    zsmul_eq_mul,Int.cast_pow,Int.cast_neg,Int.cast_one, nsmul_eq_mul,Pi.mul_apply,Pi.natCast_apply]
  have hc := covector_contraction (fderiv ℂ g y) y v
  simp only [mul_assoc] at hc
  rw [show (∑ i : Fin 5, (-1 : ℂ)^i.val * ((fderiv ℂ g y) (v i) *
      volume (Matrix.vecCons y (i.removeNth v)))) = _ from hc]
  push_cast
  ring

def primitive (y : V) : Form 4 := ((1/3 : ℂ) / q y) • volume.curryLeft y

private theorem dq (y : V) : HasFDerivAt q
    ((∑ i : Fin 5, (3 * y i ^ 2) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) i) - 0) y := by
  apply HasFDerivAt.sub _ (hasFDerivAt_const 1 y)
  apply HasFDerivAt.fun_sum
  intro i _
  simpa using ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) i).hasFDerivAt.pow 3)

theorem affine_pole_reduction (y : V) (hy : q y ≠ 0) :
    extDeriv primitive y = ((2/3 : ℂ)/q y - 1/q y^2) • volume := by
  have h := ((hasDerivAt_inv hy).comp_hasFDerivAt y (dq y)).const_smul (1/3 : ℂ)
  rw [show ((1/3 : ℂ) • ((fun t : ℂ => t⁻¹) ∘ q)) =
      (fun z => (1/3 : ℂ)/q z) from funext fun z => (div_eq_mul_inv _ _).symm] at h
  change extDeriv (fun z => ((1/3 : ℂ)/q z) • volume.curryLeft z) y = _
  rw [d_scaled_euler _ y h.differentiableAt,h.fderiv]
  congr 1
  simp only [sub_zero,_root_.smul_apply,_root_.sum_apply,ContinuousLinearMap.proj_apply,smul_eq_mul]
  have he : (∑ i : Fin 5, 3 * y i ^ 2 * y i) = 3 * (q y + 1) := by
    simp only [q,sub_add_cancel,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [he]
  field_simp
  ring

/-- Comparison with the actual rational projective five-form on every normalized chart. -/
theorem chart_reduction (i : Fin 6) (y : V) (hy : q y ≠ 0) :
    chartDoublePole i y = (-(-1 : ℂ)^i.val) •
      (((2/3 : ℂ)/q y) • volume - extDeriv primitive y) := by
  rw [affine_pole_reduction y hy]
  ext v
  change -(-1 : ℂ)^i.val / q y^2 * Matrix.det v =
    -(-1 : ℂ)^i.val * ((2/3/q y) * Matrix.det v - (2/3/q y - 1/q y^2) * Matrix.det v)
  ring

/-- Exterior differentiation of a holomorphic form commutes with viewing it as a real form. -/
theorem restrict_extDeriv {n : ℕ} {ω : V → Form n} {y : V} (hω : DifferentiableAt ℂ ω y) :
    extDeriv (fun x => (ω x).restrictScalars ℝ) y = (extDeriv ω y).restrictScalars ℝ := by
  let L := (ContinuousAlternatingMap.restrictScalarsLI ℝ (𝕜 := ℂ) (E := V) (F := ℂ)
    (ι := Fin n)).toContinuousLinearMap
  change extDeriv (L ∘ ω) y = _
  rw [extDeriv, (L.hasFDerivAt.comp y (hω.hasFDerivAt.restrictScalars ℝ)).fderiv]
  ext v
  simp only [ContinuousAlternatingMap.coe_restrictScalars,extDeriv,alternatizeUncurryFin_apply,
    ContinuousLinearMap.comp_apply]
  rfl

theorem primitive_differentiableAt {y : V} (hy : q y ≠ 0) : DifferentiableAt ℂ primitive y := by
  have h := ((hasDerivAt_inv hy).comp_hasFDerivAt y (dq y)).const_smul (1/3 : ℂ)
  rw [show ((1/3 : ℂ) • ((fun t : ℂ => t⁻¹) ∘ q)) =
      (fun z => (1/3 : ℂ)/q z) from funext fun z => (div_eq_mul_inv _ _).symm] at h
  exact h.differentiableAt.fun_smul volume.curryLeft.differentiableAt

theorem real_affine_pole_reduction (y : V) (hy : q y ≠ 0) :
    extDeriv (fun z => (primitive z).restrictScalars ℝ) y =
      (((2/3 : ℂ)/q y - 1/q y^2) • volume).restrictScalars ℝ := by
  rw [restrict_extDeriv (primitive_differentiableAt hy),affine_pole_reduction y hy]

/-- The normalized Euler vector is transverse to the Fermat fibre with derivative one. -/
theorem euler_transverse (y : V) (hy : q y = 0) : fderiv ℂ q y ((1/3 : ℂ) • y) = 1 := by
  rw [(dq y).fderiv]
  simp only [sub_zero,_root_.sum_apply,_root_.smul_apply,ContinuousLinearMap.proj_apply,
    Pi.smul_apply,smul_eq_mul]
  have e : ∑ i, 3 * y i^2 * ((1/3) * y i) = ∑ i, y i^3 :=
    Finset.sum_congr rfl fun i _ => by ring
  rw [e]
  exact sub_eq_zero.mp hy

theorem tangent_of_level {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → V} {x : E} (hf : DifferentiableAt ℝ f x) (hc : ∀ t, q (f t) = 0) (v : E) :
    ∑ i, f x i ^ 2 * fderiv ℝ f x v i = 0 := by
  have hd := ((dq (f x)).restrictScalars ℝ).comp x hf.hasFDerivAt
  rw [show q ∘ f = fun _ => 0 from funext hc] at hd
  have he := congrArg (fun L : E →L[ℝ] ℂ => L v)
    (hd.unique (hasFDerivAt_const (0 : ℂ) x))
  simp only [ContinuousLinearMap.comp_apply,sub_zero,_root_.zero_apply] at he
  change (∑ i : Fin 5, (3 * f x i ^ 2) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) i)
    (fderiv ℝ f x v) = 0 at he
  simp only [_root_.sum_apply,_root_.smul_apply,ContinuousLinearMap.proj_apply,smul_eq_mul,
    mul_assoc,← Finset.mul_sum] at he
  exact (mul_eq_zero.mp he).resolve_left (by norm_num)

set_option maxRecDepth 4096 in
/-- Contracting the simple-pole numerator with that transverse vector gives the
affine residue on the tangent lifts used by the official integral. -/
theorem local_residue_on_last_chart (p : OMA.S_wp_hodge_conjecture.HSpace 5)
    (v : Fin 4 → OMA.S_wp_hodge_conjecture.HSpace 5) :
    ((2/3 : ℂ) • volume).curryLeft ((1/3 : ℂ) • chartCoordinates p) (chartVelocities p v) =
      (2/9 : ℂ) * affineForm p v := by
  rw [show ((2/3 : ℂ) • volume).curryLeft ((1/3 : ℂ) • chartCoordinates p) =
    (1/3 : ℂ) • ((2/3 : ℂ) • volume).curryLeft (chartCoordinates p) from map_smul _ _ _]
  simp only [coe_smul,Pi.smul_apply,smul_eq_mul,curryLeft_apply_apply]
  rw [affineForm_apply]
  let d := Matrix.det (Matrix.vecCons (chartCoordinates p) (chartVelocities p v))
  change (1/3 : ℂ) * ((2/3 : ℂ) * d) = (2/9 : ℂ) * d
  ring

end
end OMA.FermatFourfold.Pham.PoleReduction
