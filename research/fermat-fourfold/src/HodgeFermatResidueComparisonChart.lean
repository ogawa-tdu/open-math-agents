import HodgeFermatResidueComparisonGauge

/-! # Moving homogeneous normals in the last affine coordinate chart -/
namespace OMA.FermatFourfold.Pham.AffineTransgression
noncomputable section
set_option maxRecDepth 4096
open MovingResidue

def level (y : V) := ∑ i, y i ^ 3

/-- The projective transverse direction, written in the last chart and
then with the Euler normal subtracted. -/
def chartTangent (W : V → MovingResidue.Vector) (y : V) : V :=
  fun i => W y i.castSucc + W y (Fin.last 5) * y i - y i

theorem chartTangent_smooth (W : V → MovingResidue.Vector) {r : ℕ} (hW : ContDiff ℝ r W) :
    ContDiff ℝ r (chartTangent W) := by
  apply contDiff_pi.mpr
  intro i
  have coord : ContDiff ℝ r (fun y : V => y i) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℂ) i).contDiff
  exact (((contDiff_pi.mp hW) i.castSucc).add (((contDiff_pi.mp hW) (Fin.last 5)).mul coord)).sub coord

private theorem chartTangent_pair (W : V → MovingResidue.Vector)
    (hW : ∀ y, first (chartLift y) (W y) = 1) (y : V) :
    pair (cubicNormal y) (chartTangent W y) = (1 - W y (Fin.last 5)) * (1 - level y) := by
  have hw := hW y
  rw [first,Fin.sum_univ_castSucc] at hw
  simp only [chartLift, Fin.snoc_last, Fin.snoc_castSucc, even_two.neg_pow, one_pow,one_mul] at hw
  have he : pair (cubicNormal y) (chartTangent W y) =
      (∑ i : Fin 5, y i ^ 2 * W y i.castSucc) + W y (Fin.last 5) * level y - level y := by
    simp only [pair,cubicNormal,chartTangent,level,Finset.mul_sum,← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [he]
  linear_combination hw

private def line (y v : V) (t : ℝ) := y + t • v

private theorem line_deriv (y v : V) : HasDerivAt (line y v) v 0 := by
  change HasDerivAt (fun t : ℝ => y + t • v) v 0
  simpa only [id_eq,one_smul] using (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y)

private theorem along_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : V → E} {y : V} (v : V) (hf : DifferentiableAt ℝ f y) :
    HasDerivAt (fun t => f (line y v t)) (fderiv ℝ f y v) 0 := by
  have h0 : line y v 0 = y := by simp [line]
  have h := (h0.symm ▸ hf.hasFDerivAt : HasFDerivAt f (fderiv ℝ f y) (line y v 0))
  exact h.comp_hasDerivAt 0 (line_deriv y v)

private theorem along_coord (y v : V) (i : Fin 5) :
    HasDerivAt (fun t => line y v t i) (v i) 0 :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℂ) i).hasFDerivAt.comp_hasDerivAt _ (line_deriv ..)

private theorem level_deriv (y v : V) :
    HasDerivAt (fun t => level (line y v t)) (3 * pair (cubicNormal y) v) 0 := by
  have h := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => (along_coord y v i).fun_pow (n := 3))
  simpa [line,level,pair,cubicNormal,Finset.mul_sum,mul_assoc] using h

private theorem tangent_derivative (W : V → MovingResidue.Vector) (y v : V)
    (hW : DifferentiableAt ℝ W y) (hN : ∀ x, first (chartLift x) (W x) = 1) (hy : level y = 1)
    (hv : pair (cubicNormal y) v = 0) (hu : DifferentiableAt ℝ (chartTangent W) y) :
    pair (cubicNormal y) (fderiv ℝ (chartTangent W) y v) =
      -2 * pair (mixedNormal y (chartTangent W y)) v := by
  let U := chartTangent W
  let p := line y v
  have h0 : p 0 = y := by simp [p,line]
  have dU (i : Fin 5) : HasDerivAt (fun t => U (p t) i) (fderiv ℝ U y v i) 0 :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℂ) i).hasFDerivAt.comp_hasDerivAt 0 (along_line v hu)
  have dW : HasDerivAt (fun t => W (p t) (Fin.last 5)) (fderiv ℝ W y v (Fin.last 5)) 0 :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℂ) (Fin.last 5)).hasFDerivAt.comp_hasDerivAt 0
      (along_line v hW)
  have lhs := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
    ((along_coord y v i).fun_pow (n := 2)).mul (dU i))
  have rhs := ((hasDerivAt_const (0 : ℝ) (1 : ℂ)).sub dW).mul
    ((hasDerivAt_const (0 : ℝ) (1 : ℂ)).sub (level_deriv y v))
  have e : (fun t => pair (cubicNormal (p t)) (U (p t))) =
      fun t => (1-W (p t) (Fin.last 5))*(1-level (p t)) := funext (fun t => chartTangent_pair W hN (p t))
  change HasDerivAt (fun t => pair (cubicNormal (p t)) (U (p t))) _ 0 at lhs
  change HasDerivAt (fun t => (1-W (p t) (Fin.last 5))*(1-level (p t))) _ 0 at rhs
  rw [e] at lhs
  have h := lhs.unique rhs
  simp [p,line,hy,hv,Pi.sub_apply] at h
  change _ = -2 * pair (mixedNormal y (U y)) v
  have hs : (∑ i, ((2*y i*v i)*U y i + y i ^ 2 * fderiv ℝ U y v i)) =
      2 * pair (mixedNormal y (U y)) v + pair (cubicNormal y) (fderiv ℝ U y v) := by
    simp only [pair,cubicNormal,mixedNormal,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have h' : (∑ i, ((2*y i*v i)*U y i + y i ^ 2 * fderiv ℝ U y v i)) = 0 := by
    convert h using 1
  rw [hs] at h'
  linear_combination h'

theorem normal_coefficient_eq_exact (W : V → MovingResidue.Vector) (hW : ContDiff ℝ 1 W)
    (hN : ∀ x, first (chartLift x) (W x) = 1) (y : V) (v : Tangents) (hy : level y = 1)
    (hv : ∀ i, pair (cubicNormal y) (v i) = 0) :
    affineCoefficient y (y+chartTangent W y) v
      (fun i => v i + fderiv ℝ (chartTangent W) y (v i)) =
      (2/9 : ℂ) * frameDet y v + extDeriv (primitive (chartTangent W)) y v := by
  have hu := (chartTangent_smooth W hW).differentiable (by norm_num) y
  have h₁ : pair (cubicNormal y) y = 1 := by
    simpa only [pair,cubicNormal,level,← pow_succ] using hy
  exact coefficient_eq_radial_add_extDeriv _ _ _ hu h₁
    (by rw [chartTangent_pair W hN y,hy,sub_self,mul_zero]) hv
    (fun i => tangent_derivative W y (v i) (hW.differentiable (by norm_num) y) hN hy (hv i) hu)

private theorem gauge_value (W : V → MovingResidue.Vector) (y : V) :
    W y + (W y (Fin.last 5)) • chartLift y = tangentLift (y + chartTangent W y) := by
  funext j
  induction j using Fin.lastCases with
  | last => simp only [chartLift,tangentLift,Fin.snoc_last,Pi.add_apply,Pi.smul_apply,smul_eq_mul]; ring
  | cast j => simp only [chartLift,tangentLift,chartTangent,Fin.snoc_castSucc,Pi.add_apply,Pi.smul_apply,smul_eq_mul]; ring

private theorem gauge_derivative (W : V → MovingResidue.Vector) (hW : ContDiff ℝ 1 W) (y v : V) :
    fderiv ℝ W y v + (fderiv ℝ W y v (Fin.last 5)) • chartLift y + W y (Fin.last 5) • tangentLift v =
      tangentLift (v + fderiv ℝ (chartTangent W) y v) := by
  let p := line y v
  have h0 : p 0 = y := by simp [p,line]
  have dW (j : Fin 6) : HasDerivAt (fun t => W (p t) j) (fderiv ℝ W y v j) 0 :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℂ) j).hasFDerivAt.comp_hasDerivAt 0
      (along_line v (hW.differentiable (by norm_num) y))
  have dU (i : Fin 5) : HasDerivAt (fun t => chartTangent W (p t) i) (fderiv ℝ (chartTangent W) y v i) 0 :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℂ) i).hasFDerivAt.comp_hasDerivAt 0
      (along_line v ((chartTangent_smooth W hW).differentiable (by norm_num) y))
  funext j
  induction j using Fin.lastCases with
  | last => simp only [chartLift,tangentLift,Fin.snoc_last,Pi.add_apply,Pi.smul_apply,smul_eq_mul]; ring
  | cast i =>
    have he := ((dW i.castSucc).add ((dW (Fin.last 5)).mul (along_coord y v i))).sub (along_coord y v i)
    have hh := (dU i).unique he
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,chartLift,tangentLift,Fin.snoc_castSucc]
    change fderiv ℝ W y v i.castSucc + fderiv ℝ W y v (Fin.last 5) * y i + W y (Fin.last 5) * v i =
      v i + fderiv ℝ (chartTangent W) y v i
    rw [hh]
    simp [p,line]
    ring

theorem homogeneous_coefficient_eq_exact (W : V → MovingResidue.Vector) (hW : ContDiff ℝ 1 W)
    (hN : ∀ x, first (chartLift x) (W x) = 1) (y : V) (v : Tangents) (hy : level y = 1)
    (hv : ∀ i, pair (cubicNormal y) (v i) = 0) :
    coefficient (chartLift y) (W y) (fun i => tangentLift (v i)) (fun i => fderiv ℝ W y (v i)) =
      (2/9 : ℂ) * frameDet y v + extDeriv (primitive (chartTangent W)) y v := by
  have hz : fermatValue (chartLift y) = 0 := by rw [chartLift_value,show (∑ i, y i^3) = 1 from hy,sub_self]
  rw [← coefficient_gauge _ _ _ _ hz (hN y) (W y (Fin.last 5)) (fun i => fderiv ℝ W y (v i) (Fin.last 5))]
  simp_rw [gauge_value,gauge_derivative W hW]
  rw [coefficient_chart]
  exact normal_coefficient_eq_exact W hW hN y v hy hv

end
end OMA.FermatFourfold.Pham.AffineTransgression
