import HodgeFermatResidueIntrinsicCorrection

/-! Conjugating the Koppelman integral of the conjugated (4,0) correction
gives a smooth intrinsic (3,0) primitive on the cubic. -/
namespace OMA.FermatFourfold.Pham.GlobalResidue
open ResidueCharts KoppelmanOff Martinelli Filter
open scoped Topology ContDiff
noncomputable section
set_option maxRecDepth 4096

private abbrev Four := Martinelli.V
private def conjugateThree : TargetThree →L[ℝ] TargetThree :=
  ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ Four ℂ ℂ (Fin 3) Complex.conjCLE.toContinuousLinearMap

private def primitiveAnti := projectiveTopHomotopy conjugateCorrection

/-- The smooth intrinsic (3,0) potential for the (4,0) correction. -/
def intrinsicPotential (A : ProjectiveChart) (y : Four) : TargetThree :=
  conjugateThree (primitiveAnti.chart A y)

theorem intrinsicPotential_smooth (A : ProjectiveChart) :
    ContDiffOn ℝ ∞ (intrinsicPotential A) A.target :=
  conjugateThree.contDiff.comp_contDiffOn
    (projectiveTopHomotopy_smooth conjugateCorrection conjugateCorrectionCoeff_smooth A)

theorem intrinsicPotential_overlap (A B : ProjectiveChart) {y : Four} (hy : y ∈ (A.transition B).source) :
    A.pullThree B (intrinsicPotential B) y = intrinsicPotential A y := by
  ext v
  exact congrArg (fun formVal : TargetThree => star (formVal v)) (primitiveAnti.overlap A B y hy)

theorem intrinsicPotential_pure (A : ProjectiveChart) {y : Four} (hy : y ∈ A.target)
    (c : ℂ) (v : Fin 3 → Four) :
    intrinsicPotential A y (fun i => c • v i) = c^3 * intrinsicPotential A y v := by
  have he := flux_expansion (primitiveAnti.chart A y) (primitiveAnti.antiSlot A y hy)
  change star (primitiveAnti.chart A y (fun i => c • v i)) = c^3 * star (primitiveAnti.chart A y v)
  have hs (w : Fin 3 → Four) := congrArg (fun formVal : TargetThree => formVal w) he
  rw [hs (fun i => c • v i),hs v]
  simp only [ContinuousAlternatingMap.sum_apply,ContinuousAlternatingMap.smul_apply,smul_eq_mul,
    antiThreeFrame_scale,star_sum,star_mul,star_pow,star_star,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem extDeriv_conjugate {F : Four → TargetThree} {y : Four} (h : DifferentiableAt ℝ F y)
    (v : Fin 4 → Four) :
    extDeriv (fun z => conjugateThree (F z)) y v = star (extDeriv F y v) := by
  have he := (conjugateThree.hasFDerivAt.comp y h.hasFDerivAt).fderiv
  change (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ Four ℂ
    (fderiv ℝ (conjugateThree ∘ F) y)) v = _
  rw [he]
  simp only [extDeriv,ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply,
    ContinuousAlternatingMap.alternatizeUncurryFin_apply,ContinuousLinearMap.comp_apply,star_sum]
  apply Finset.sum_congr rfl
  intro i _
  change _ • (star _) = star (_ • _)
  simp only [zsmul_eq_mul,star_mul,star_intCast]
  exact mul_comm _ _

/-- The (4,0) projection of the exterior derivative is exactly the original
ambient correction evaluated on all graph tangent tuples. -/
theorem intrinsicPotential_derivative (A : ProjectiveChart) {y : Four} (hy : y ∈ A.target)
    (v : Fin 4 → Four) :
    (extDeriv (intrinsicPotential A) y v + extDeriv (intrinsicPotential A) y (fun i => Complex.I • v i))/2 =
      correction (A.point y) (fun i => fderiv ℝ A.point y (v i)) := by
  have hs := ((projectiveTopHomotopy_smooth conjugateCorrection conjugateCorrectionCoeff_smooth A).contDiffAt
    (A.hol.1.mem_nhds hy)).differentiableAt (by simp)
  have h := (projective_top_homotopy conjugateCorrection A hy v).trans (conjugateCorrection_eval A hy v)
  have hc := congrArg star h
  simp only [dbarThree,star_div₀,star_add,star_ofNat,star_star] at hc
  unfold intrinsicPotential primitiveAnti
  rw [extDeriv_conjugate hs,extDeriv_conjugate hs]
  exact hc

end
end OMA.FermatFourfold.Pham.GlobalResidue
