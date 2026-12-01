import HodgeFermatGlobalResidueType

/-! # The smooth (4,0) term of the normal-circle residue

The second-order Taylor coefficient of the cubic along the normalized
normal contributes a (4,0) term. Both terms extend to the entire official
ambient matrix space and pull back to their homogeneous formulas on every
differentiable lift. -/

namespace OMA.FermatFourfold.Pham.GlobalResidue
open OMA.S_wp_hodge_conjecture OMA.HolomorphicSurface
noncomputable section
set_option maxRecDepth 4096

def contraction (z : V) : ℂ := ∑ i, z i * star (z i)^4

def correctionNumerator (z : V) : AForm 4 := contraction z • baseFour z

def holomorphicComponent (z : V) : AForm 4 :=
  ((-2/9 : ℂ) / (mass z : ℂ)^3) • correctionNumerator z

private theorem volume_det (a : Fin 6 → V) : volume a = Matrix.det a := rfl

theorem baseFour_apply (z : V) (v : Fin 4 → V) :
    baseFour z v = Matrix.det (Matrix.vecCons z (Matrix.vecCons (normal z) v)) := by
  simp only [baseFour,ContinuousAlternatingMap.curryLeft_apply_apply,
    ContinuousAlternatingMap.coe_restrictScalars,volume_det]

theorem contraction_smooth (r : ℕ) : ContDiff ℝ r contraction := by
  apply ContDiff.sum
  intro j _
  let P := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℂ) j
  exact P.contDiff.mul ((Complex.conjCLE.contDiff.comp P.contDiff).pow 4)

theorem correctionNumerator_smooth (r : ℕ) : ContDiff ℝ r correctionNumerator :=
  (contraction_smooth r).smul (baseFour_smooth r)

theorem contraction_smul (c : ℂ) (z : V) :
    contraction (c • z) = (c * star c^4) * contraction z := by
  simp only [contraction,Pi.smul_apply,smul_eq_mul,star_mul',mul_pow,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

private def frame (z : V) (v : Fin 4 → V) : Matrix (Fin 6) (Fin 6) ℂ :=
  Matrix.vecCons z (Matrix.vecCons (normal z) v)

private def frameChange (c a : ℂ) (b : Fin 4 → ℂ) : Matrix (Fin 6) (Fin 6) ℂ :=
  fun k l => (if l = k then ![c,star c^2,a,a,a,a] k else 0) +
    (if l = 0 then Matrix.vecCons 0 (Matrix.vecCons 0 b) k else 0)

private theorem frameChange_det (c a : ℂ) (b : Fin 4 → ℂ) :
    (frameChange c a b).det = c * star c ^ 2 * a^4 := by
  have hl : (frameChange c a b).IsLowerTriangular := by
    intro k l h
    change k < l at h
    have h0 : l ≠ 0 := fun e => (Fin.not_lt_zero k) (e ▸ h)
    simp [frameChange,ne_of_gt h,h0]
  rw [Matrix.det_of_isLowerTriangular _ hl]
  simp [Fin.prod_univ_succ,frameChange]
  ring

private theorem frame_change (z : V) (v : Fin 4 → V) (c a : ℂ) (b : Fin 4 → ℂ) :
    frame (c • z) (fun j => a • v j + b j • z) = frameChange c a b * frame z v := by
  funext k l
  simp only [Matrix.mul_apply,frameChange,add_mul,ite_mul,zero_mul,Finset.sum_add_distrib,
    Finset.sum_ite_eq',Finset.mem_univ,if_true]
  fin_cases k <;> (simp [frame,normal,Pi.smul_apply,smul_eq_mul,mul_pow]; try ring)

theorem baseFour_change (z : V) (v : Fin 4 → V) (c a : ℂ) (b : Fin 4 → ℂ) :
    baseFour (c • z) (fun j => a • v j + b j • z) =
      (c * star c ^ 2 * a^4) * baseFour z v := by
  simp only [baseFour_apply]
  change (frame _ _).det = _ * (frame z v).det
  rw [frame_change,Matrix.det_mul,frameChange_det]

theorem correctionNumerator_lift (z : V) (v : Fin 4 → V) (a : ℂ) (b : Fin 4 → ℂ) :
    correctionNumerator (a • z) (fun j => a • v j + b j • z) =
      (Complex.normSq a : ℂ)^6 * correctionNumerator z v := by
  simp only [correctionNumerator,ContinuousAlternatingMap.smul_apply,smul_eq_mul,baseFour_change,
    contraction_smul,Complex.normSq_eq_conj_mul_self]
  change _ = (star a * a)^6 * _
  ring

theorem holomorphicComponent_type (z : V) (v : Fin 4 → V) (a : ℂ) :
    holomorphicComponent z (fun j => a • v j) = a^4 * holomorphicComponent z v := by
  have h := baseFour_change z v 1 a (fun _ => 0)
  simp only [one_smul,zero_smul,add_zero,star_one,one_pow,mul_one,one_mul] at h
  simp only [holomorphicComponent,correctionNumerator,ContinuousAlternatingMap.smul_apply,smul_eq_mul,h]
  ring

def thirdDenominator (p : HSpace 5) : ℝ :=
  (∑ j, mass (column j p)^3) + Complex.normSq ((∑ i, p (i,i)) - 1)

theorem thirdDenominator_pos (p : HSpace 5) : 0 < thirdDenominator p := by
  have hc (j : Fin 6) : 0 ≤ mass (column j p)^3 := pow_nonneg (mass_nonneg _) _
  have h₁ : 0 ≤ ∑ j, mass (column j p)^3 := Finset.sum_nonneg fun j _ => hc j
  have h₂ := Complex.normSq_nonneg ((∑ i, p (i,i)) - 1)
  by_contra! h
  unfold thirdDenominator at h
  have hs : ∑ j, mass (column j p)^3 = 0 := by linarith
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun j (_ : j ∈ Finset.univ) => hc j)).mp hs
  have hm (j : Fin 6) : mass (column j p) = 0 :=
    (pow_eq_zero_iff (by decide : 3 ≠ 0)).mp (hz j (Finset.mem_univ j))
  have hd := denominator_pos p
  simp only [denominator,hm,zero_pow (by decide : 2 ≠ 0),Finset.sum_const_zero,zero_add] at hd
  linarith

theorem thirdDenominator_smooth (r : ℕ) : ContDiff ℝ r thirdDenominator := by
  have diff : ContDiff ℝ r Complex.normSq := by
    change ContDiff ℝ r (fun v : ℂ => Complex.reCLM v * Complex.reCLM v + Complex.imCLM v * Complex.imCLM v)
    fun_prop
  have tr : ContDiff ℝ r (fun p : HSpace 5 => (∑ i, p (i,i)) - 1) := by fun_prop
  exact (ContDiff.sum fun j _ => ((mass_smooth r).comp (column j).contDiff).pow 3).add (diff.comp tr)

def correction : AmbientForm (HSpace 5) 4 := fun p =>
  ((-2/9 : ℂ) / thirdDenominator p) •
      ∑ j : Fin 6, (correctionNumerator (column j p)).compContinuousLinearMap (column j)

theorem correction_smooth (r : ℕ) : ContDiff ℝ r correction := by
  have hsR : ContDiff ℝ r (fun p => (-2/9 : ℝ) / thirdDenominator p) :=
    contDiff_const.div (thirdDenominator_smooth r) (fun p => (thirdDenominator_pos p).ne')
  have hs : ContDiff ℝ r (fun p => (-2/9 : ℂ) / thirdDenominator p) := by
    simpa [Function.comp_def] using Complex.ofRealCLM.contDiff.comp hsR
  apply hs.smul
  apply ContDiff.sum
  intro j _
  let P : AForm 4 →L[ℝ] (HSpace 5 [⋀^Fin 4]→L[ℝ] ℂ) :=
    ContinuousAlternatingMap.compContinuousLinearMapCLM (F := ℂ) (column j)
  exact P.contDiff.comp ((correctionNumerator_smooth r).comp (column j).contDiff)

def mixed : AmbientForm (HSpace 5) 4 := form + correction

theorem mixed_smooth (r : ℕ) : ContDiff ℝ r mixed := (form_smooth r).add (correction_smooth r)

end
end OMA.FermatFourfold.Pham.GlobalResidue
