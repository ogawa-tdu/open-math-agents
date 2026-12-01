import HodgeFermatResidueChamberChain
import HodgeFermatGlobalResidueMixed

/-! # Local-to-projective change of variables in the official Pham integral -/
namespace OMA.FermatFourfold.Pham.ResidueChart
open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles OMA.HolomorphicSurface
open OMA.SmoothStokes MeasureTheory
noncomputable section
set_option maxRecDepth 4096

def pullForm (ω : AmbientForm (HSpace 5) 4) (y : ChartVector) : ChartVector [⋀^Fin 4]→L[ℝ] ℂ :=
  (ω (embedding y)).compContinuousLinearMap (fderiv ℝ embedding y)

theorem simplex_change_coordinates (ω : AmbientForm (HSpace 5) 4) (s : Finset (Fin 5)) :
    simplexPeriod ω (chamber s) = simplexIntegral (pullForm ω) (simplex s) := by
  apply setIntegral_congr_fun affine_compact.measurableSet
  intro x hx
  have h := extension_values (parametrization_smooth s) (σ := simplex s) (fun _ => rfl) hx
  have h' := extension_values (σ := chamber s)
    (f := embedding ∘ parametrization s) (fun r => (embedding_smooth r).comp (parametrization_smooth s r))
    (fun t => (chamber_coordinate_rep s t).symm) hx
  dsimp only
  rw [h.1,h.2,h'.1,h'.2,fderiv_comp x ((embedding_smooth 1).differentiable (by simp) _)
    ((parametrization_smooth s 1).differentiable (by simp) _)]
  rfl

theorem period_change_coordinates (ω : AmbientForm (HSpace 5) 4) :
    period ω cycle.val = chainIntegral (pullForm ω) affineCycle.val := by
  rw [← periodLinear_apply,← chainIntegralLinear_apply,affineCycle_sum]
  change periodLinear ω chain = _
  rw [chain,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro s _
  simp only [periodLinear,chainIntegralLinear,Finsupp.linearCombination_single,simplex_change_coordinates]

def eulerForm (y : ChartVector) : ChartVector [⋀^Fin 4]→L[ℝ] ℂ :=
  (PoleReduction.volume.curryLeft y).restrictScalars ℝ

theorem eulerForm_apply (y : ChartVector) (v : Fin 4 → ChartVector) :
    eulerForm y v = Matrix.det (Matrix.vecCons y v) := by
  rw [eulerForm,ContinuousAlternatingMap.coe_restrictScalars,ContinuousAlternatingMap.curryLeft_apply_apply]
  exact (rfl : PoleReduction.volume (Matrix.vecCons y v) = _)

theorem affine_pullback : pullForm affineForm = eulerForm := by
  funext y
  ext v
  change affineForm (embedding y) (fun i => fderiv ℝ embedding y (v i)) = _
  rw [affineForm_apply,eulerForm_apply]
  have hcoord (i : Fin 5) : readCoord i ∘ embedding = fun z => z i :=
    funext fun z => congrFun (coordinates_embedding z) i
  have hd : embedding y (Fin.last 5,Fin.last 5) ≠ 0 := by
    change (chartLift y (Fin.last 5) * star (chartLift y (Fin.last 5))) / _ ≠ 0
    simp only [chartLift,Fin.snoc_last,star_neg,star_one,neg_mul_neg,one_mul]
    exact div_ne_zero one_ne_zero (projPt_den_ne_zero (chartLift_ne y))
  have ht (k : Fin 4) (i : Fin 5) : fderiv ℝ (readCoord i) (embedding y) (fderiv ℝ embedding y (v k)) = v k i := by
    have eqn := ((readCoord_differentiableAt i _ hd).hasFDerivAt.comp y
      ((embedding_smooth 1).differentiable (by simp) y).hasFDerivAt)
    rw [hcoord] at eqn
    exact congrArg (fun L : ChartVector →L[ℝ] ℂ => L (v k))
      (eqn.unique (hasFDerivAt_apply i y))
  apply congrArg Matrix.det
  apply congrArg₂ Matrix.vecCons (coordinates_embedding y)
  exact funext fun k => funext fun i => ht k i

attribute [local irreducible] GlobalResidue.mixed GlobalResidue.homogeneous GlobalResidue.holomorphicComponent

theorem mixed_pullback (y : ChartVector) (v : Fin 4 → ChartVector) :
    pullForm GlobalResidue.mixed y v =
      GlobalResidue.homogeneous (chartLift y) (fun j => tangentLift (v j)) +
      GlobalResidue.holomorphicComponent (chartLift y) (fun j => tangentLift (v j)) := by
  let a := fun i : Fin 4 => fderiv ℝ chartLift y (v i)
  have ha : a = fun i => tangentLift (v i) := funext fun i => AffineTransgression.chartLift_fderiv y (v i)
  have eqn := GlobalResidue.mixed_pullback (g := chartLift) (u := y) (chartLift_ne y)
    ((chartLift_smooth 1).differentiable (by simp) y) v
  rw [pullForm,ContinuousAlternatingMap.compContinuousLinearMap_apply]
  unfold embedding
  exact eqn.trans (congrArg (fun w : Fin 4 → GlobalResidue.V =>
    GlobalResidue.homogeneous (chartLift y) w + GlobalResidue.holomorphicComponent (chartLift y) w) ha)

private def integrand (α : AmbientForm ChartVector 4) (σ : Simplex 4 ChartVector) (t : Param 4) :=
  α (simplexExtension σ t) (fun i => fderiv ℝ (simplexExtension σ) t (Pi.single i 1))

private theorem integrable_form {α : AmbientForm ChartVector 4} (hα : Continuous α)
    {σ : Simplex 4 ChartVector} (hs : IsSmoothSimplex σ) :
    IntegrableOn (integrand α σ) (OMA.S_wp_hodge_conjecture.stdSimplex 4) := by
  let e := simplexExtension σ
  have de : ContDiff ℝ (↑(2 : ℕ)) e := by
    simpa only [e,simplexExtension,dif_pos hs] using (hs.choose_spec.1 2)
  have hv : Continuous (fun t : Param 4 => fun i : Fin 4 => fderiv ℝ e t (Pi.single i (1 : ℝ))) :=
    continuous_pi fun i => (de.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hf := ContinuousAlternatingMap.uniformContinuous_toContinuousMultilinearMap.continuous.comp
    (hα.comp de.continuous)
  exact (continuous_eval.comp (hf.prodMk hv)).continuousOn.integrableOn_compact affine_compact

/-- A tangential exact error on the affine fibre gives exactly its integrated
value on the displayed smooth affine four-chain. -/
theorem period_of_affine_difference (ω : AmbientForm (HSpace 5) 4)
    (α : AmbientForm ChartVector 4) (hα : Continuous α)
    (h : ∀ (y : ChartVector) (v : Fin 4 → ChartVector), (∑ i, y i^3) = 1 →
      (∀ j, ∑ i, y i^2 * v j i = 0) → pullForm ω y v = (2/9 : ℂ) * eulerForm y v + α y v) :
    period ω cycle.val = (2/9 : ℂ) * period affineForm cycle.val + chainIntegral α affineCycle.val := by
  rw [period_change_coordinates,period_change_coordinates,affine_pullback]
  have heuler : Continuous eulerForm := (ContinuousAlternatingMap.restrictScalarsLI ℝ).continuous.comp
    PoleReduction.volume.curryLeft.continuous
  have hs (s : Finset (Fin 5)) : simplexIntegral (pullForm ω) (simplex s) =
      (2/9 : ℂ) * simplexIntegral eulerForm (simplex s) + simplexIntegral α (simplex s) := by
    change _ = (2/9 : ℂ) * (∫ t in OMA.S_wp_hodge_conjecture.stdSimplex 4, integrand eulerForm (simplex s) t) +
      (∫ t in OMA.S_wp_hodge_conjecture.stdSimplex 4, integrand α (simplex s) t)
    rw [← integral_const_mul,← integral_add ((integrable_form heuler (simplex_smooth s)).const_mul _)
      (integrable_form hα (simplex_smooth s))]
    apply setIntegral_congr_fun affine_compact.measurableSet
    intro t ht
    obtain ⟨he,hd⟩ := extension_values (parametrization_smooth s) (σ := simplex s) (fun _ => rfl) ht
    dsimp only [integrand]
    rw [he,hd]
    exact h _ _ (parametrization_level s t) (fun k => parametrization_tangent s t _)
  simp only [← chainIntegralLinear_apply,affineCycle_sum,map_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  simp only [chainIntegralLinear,Finsupp.linearCombination_single,Rat.smul_def,hs]
  ring

end
end OMA.FermatFourfold.Pham.ResidueChart
