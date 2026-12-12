import HodgeFermatResidueGraphFactor
import HodgeFermatKoppelmanIntegralForms

/-! Transfer the intrinsic equation for a smooth (3,0) potential to every
one of the six normalized residue charts, after ambient extension. -/
namespace OMA.FermatFourfold.Pham.GlobalResidue
open OMA.S_wp_hodge_conjecture ClosedChart ResidueCharts Filter KoppelmanOff
open scoped Topology
noncomputable section

private theorem chartPull_graph {σ : Equiv.Perm (Fin 6)} {A : ProjectiveChart}
    {f : W → HChartSpace 4} {y : W} (hy : f y ∈ A.target) (hf : DifferentiableAt ℂ f y)
    (he : A.point ∘ f =ᶠ[𝓝 y] param σ) {k : ℕ} (E : AmbientForm (HSpace 5) k) (w : Fin k → W) :
    chartPull σ E y w = E (A.point (f y))
      (fun i => fderiv ℝ A.point (f y) (fderiv ℂ f y (w i))) := by
  have hD := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp y (((A.point_smoothOn 1).contDiffAt (A.hol.1.mem_nhds hy)).differentiableAt one_ne_zero)
      (hf.restrictScalars ℝ),(hf.hasFDerivAt.restrictScalars ℝ).fderiv] at hD
  have hp : A.point (f y) = param σ y := he.self_of_nhds
  change E (param σ y) (fun i => fderiv ℝ (param σ) y (w i)) = _
  rw [← hp,← hD]
  rfl

/-- Agreement on the cubic determines the tangential exterior derivative.
In particular the ambient extension can be chosen independently of its
normal derivatives. -/
theorem graphPotential_to_chartPotential (F : ProjectiveChart → HChartSpace 4 → TargetThree)
    (E : AmbientForm (HSpace 5) 3) (hE : ∀ n : ℕ, ContDiff ℝ n E)
    (hext : ∀ A y, y ∈ A.target →
      (E (A.point y)).compContinuousLinearMap (fderiv ℝ A.point y) = F A y)
    (hpure : ∀ A y, y ∈ A.target → ∀ (a : ℂ) (v : Fin 3 → HChartSpace 4),
      F A y (fun i => a • v i) = a^3 * F A y v)
    (hder : ∀ A y, y ∈ A.target → ∀ v : Fin 4 → HChartSpace 4,
      (extDeriv (F A) y v + extDeriv (F A) y (fun i => Complex.I • v i))/2 =
        correction (A.point y) (fun i => fderiv ℝ A.point y (v i))) :
    ChartPotential E := by
  have hd (A : ProjectiveChart) {z : HChartSpace 4} (hz : z ∈ A.target) (v : Fin 4 → HChartSpace 4) :
      extDeriv (F A) z v = extDeriv E (A.point z) (fun i => fderiv ℝ A.point z (v i)) := by
    have hh : F A =ᶠ[𝓝 z] (fun t => (E (A.point t)).compContinuousLinearMap (fderiv ℝ A.point t)) := by
      filter_upwards [A.hol.1.mem_nhds hz] with t ht using (hext A t ht).symm
    rw [hh.extDeriv_eq, extDeriv_pullback ((hE 1).differentiable one_ne_zero _)
      ((A.point_smoothOn 2).contDiffAt (A.hol.1.mem_nhds hz)) (by simp)]
    rfl
  refine ⟨hE,?_,?_⟩
  · intro j y hy a v
    obtain ⟨A,f,hz,hf,he⟩ := exists_normalizedChart_graph (swapChart j) hy
    have hv (w : Fin 3 → W) : chartPull (swapChart j) E y w =
        F A (f y) (fun i => fderiv ℂ f y (w i)) :=
      (chartPull_graph hz hf he E w).trans (congrArg (fun T : TargetThree =>
        T (fun i => fderiv ℂ f y (w i))) (hext A (f y) hz))
    simp only [hv,map_smul]
    exact hpure A _ hz a _
  · intro j y hy v
    obtain ⟨A,f,hz,hf,he⟩ := exists_normalizedChart_graph (swapChart j) hy
    simp only [chartPull_graph hz hf he,map_smul]
    rw [← hd A hz,← hd A hz]
    exact hder A _ hz _

end
end OMA.FermatFourfold.Pham.GlobalResidue
