import HodgeSmoothStokesFormula
import HodgeSmoothStokesPullback

/-! Stokes' formula for rational smooth singular chains in the official coordinates. -/
namespace OMA.SmoothStokes
open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles MeasureTheory
noncomputable section

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private abbrev S := OMA.S_wp_hodge_conjecture.stdSimplex

private theorem smooth_evaluation {a : Param (d+2) → E [⋀^Fin (d+1)]→L[ℝ] ℂ}
    {v : Param (d+2) → Fin (d+1) → E} (ha : ContDiff ℝ 1 a) (hv : ContDiff ℝ 1 v) :
    ContDiff ℝ 1 (fun x => a x (v x)) := by
  let F : (E [⋀^Fin (d+1)]→L[ℝ] ℂ) →L[ℝ] ContinuousMultilinearMap ℝ
      (fun _ : Fin (d+1) => E) ℂ := ContinuousAlternatingMap.toContinuousMultilinearMapCLM ℝ
  exact (F.flipMultilinear.contDiff.comp hv).clm_apply ha

/-- The exterior derivative integral on a smooth singular simplex equals the
alternating sum of the integrals over its official faces. -/
theorem stokes_simplex (ω : AmbientForm E (d+1)) (hω : ContDiff ℝ 1 ω)
    (σ : Simplex (d+2) E) (hσ : IsSmoothSimplex σ) :
    simplexIntegral (extDeriv ω) σ =
      ∑ k : Fin (d+3), (-1 : ℂ)^k.val * simplexIntegral ω (simplexFace σ k) := by
  let e := simplexExtension σ
  let a : AmbientForm (Param (d+2)) (d+1) := fun x => (ω (e x)).compContinuousLinearMap (fderiv ℝ e x)
  have he : ContDiff ℝ 2 e := by
    simpa [e,simplexExtension,dif_pos hσ] using (Classical.choose_spec hσ).1 2
  have he' : ContDiff ℝ 1 (fderiv ℝ e) :=
    (contDiff_succ_iff_fderiv (n := 1)).mp he |>.2.2
  have de := he.differentiable (by decide)
  have ha : Differentiable ℝ a := fun x =>
    (((hω.differentiable (by decide)) (e x)).comp x (de x)).continuousAlternatingMapCompContinuousLinearMap
      ((he'.differentiable (by decide)) x)
  have hm (i : Fin (d+2)) : ContDiff ℝ 1 (fun x => a x (i.removeNth (axes (d+2)))) := by
    apply smooth_evaluation (hω.comp (he.of_le (by decide)))
    exact contDiff_pi.mpr (fun j => he'.clm_apply contDiff_const)
  have hd (x : Param (d+2)) : extDeriv a x =
      (extDeriv ω (e x)).compContinuousLinearMap (fderiv ℝ e x) :=
    extDeriv_pullback (f := e) (r := 2) ((hω.differentiable (by decide)) _) he.contDiffAt (by simp)
  have left : simplexIntegral (extDeriv ω) σ = ∫ x in S (d+2), extDeriv a x (axes (d+2)) := by
    apply setIntegral_congr_fun (compact_simplex _).measurableSet
    intro x _
    simp only [hd]
    rfl
  conv_rhs => rw [Fin.sum_univ_succ]
  rw [left,stokes_standard_of_minors _ ha hm]
  simp only [Fin.val_zero,pow_zero,one_mul,Fin.val_succ]
  congr 1
  · rw [simplexIntegral_face hσ]
    simp only [faceLinear_zero_axis]
    rfl
  · apply Finset.sum_congr rfl
    intro i _
    rw [simplexIntegral_face hσ]
    simp only [faceLinear_succ_axis]
    rfl

/-- Chain-level Stokes over the official integration coordinates and boundary,
with arbitrary rational multiplicities and a complex-valued form of positive degree. -/
theorem stokes_chain (ω : AmbientForm E (d+1)) (hω : ContDiff ℝ 1 ω)
    (b : Chain (d+2) E) (hb : IsSmoothChain b) :
    chainIntegral ω (boundary (d+1) b) = chainIntegral (extDeriv ω) b := by
  classical
  simp only [← chainIntegralLinear_apply]
  have hd : ∑ s ∈ b.support, Finsupp.single s (b s) = b := Finsupp.sum_single _
  conv_lhs => rw [← hd]
  conv_rhs => rw [← hd]
  rw [map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro σ hσ
  rw [boundary_single,map_sum]
  simp only [chainIntegralLinear,Finsupp.linearCombination_single,Rat.smul_def,Rat.cast_mul,Rat.cast_pow,
    Rat.cast_neg,Rat.cast_one,stokes_simplex ω hω σ (hb σ (Finsupp.mem_support_iff.mp hσ)),
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- An exact form has zero integral over every smooth rational cycle. -/
theorem integral_extDeriv_on_cycle (ω : AmbientForm E (d+1)) (hω : ContDiff ℝ 1 ω)
    (b : Chain (d+2) E) (hb : IsSmoothChain b) (hc : boundary (d+1) b = 0) :
    chainIntegral (extDeriv ω) b = 0 := by
  rw [← stokes_chain ω hω b hb,hc,← chainIntegralLinear_apply,map_zero]

end
end OMA.SmoothStokes
