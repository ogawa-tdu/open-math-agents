import HodgeFermatKoppelmanLocal
import HodgeFermatKoppelmanLocalForms
import HodgeFermatMartinelliGluing
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! A local (0,3) primitive, obtained by integrating the compactly supported
(0,4) coefficient in four complex variables. -/
namespace OMA.FermatFourfold.Pham.Martinelli
open ResidueCharts.ProjectiveChart ContinuousAlternatingMap Set Filter
open scoped Topology ContDiff
noncomputable section

def localTopPrimitive (f : V → ℂ) (x : V) : V [⋀^Fin 3]→L[ℝ] ℂ :=
  ∑ i, localCoefficient i f x • antiThreeFrame i

theorem localTopPrimitive_smooth {f : V → ℂ} {n : ℕ∞} (hf : ContDiff ℝ n f)
    (hs : HasCompactSupport f) : ContDiff ℝ n (localTopPrimitive f) :=
  ContDiff.sum fun i _ => (localCoefficient_smooth i hf hs).smul contDiff_const

theorem localTopPrimitive_type (f : V → ℂ) (x : V) (c : ℂ) (v : Fin 3 → V) :
    localTopPrimitive f x (fun i => c • v i) = (star c)^3 * localTopPrimitive f x v := by
  simp only [localTopPrimitive, ContinuousAlternatingMap.sum_apply, coe_smul, Pi.smul_apply,
    smul_eq_mul, antiThreeFrame_scale, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The (0,4) projection of the real exterior derivative of the integral
primitive is the original top form, on every tuple of real tangent vectors. -/
theorem dbar_localTopPrimitive {f : V → ℂ} (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f)
    (x : V) (v : Fin 4 → V) :
    dbarThree (localTopPrimitive f) x v = f x * antiTopFrame v := by
  let g (i : Fin 4) (y : V) := localCoefficient i f y • antiThreeFrame i
  have hD (i : Fin 4) : DifferentiableAt ℝ (localCoefficient i f) x :=
    (localCoefficient_smooth i (n := 1) hf hs).differentiable one_ne_zero x
  have hd (i : Fin 4) : DifferentiableAt ℝ (g i) x := (hD i).smul (differentiableAt_const _)
  have hadd : extDeriv (localTopPrimitive f) x = ∑ i, extDeriv (g i) x := by
    change (alternatizeUncurryFinCLM ℝ V ℂ) (fderiv ℝ (fun y => ∑ i, g i y) x) = _
    rw [fderiv_fun_sum (fun i _ => hd i), _root_.map_sum]
    rfl
  calc
    _ = ∑ i, dbarThree (g i) x v := by
      simp only [dbarThree,hadd,ContinuousAlternatingMap.sum_apply,← Finset.sum_add_distrib,
        Finset.sum_div]
    _ = (∑ i, wirtinger (localCoefficient i f) x i) * antiTopFrame v := by
      simp only [g, dbarThree_smul_frame (hD _), Finset.sum_mul]
    _ = _ := by rw [localCoefficient_divergence hf hs]

/-- At every point of an intrinsic Fermat chart, a top coefficient that is only
C¹ on the chart admits an actual (0,3) integral primitive on a neighborhood. -/
theorem projective_local_top_homotopy (A : ResidueCharts.ProjectiveChart)
    {f : V → ℂ} (hf : ContDiffOn ℝ 1 f A.target) (a : V) (ha : a ∈ A.target) :
    ∃ (g : V → ℂ), ContDiff ℝ 1 g ∧ HasCompactSupport g ∧ tsupport g ⊆ A.target ∧
      ∀ᶠ x in 𝓝 a, ∀ v : Fin 4 → V, dbarThree (localTopPrimitive g) x v = f x * antiTopFrame v := by
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp A.hol.1 a ha
  let b : ContDiffBump a := ⟨r/4,r/2,by positivity,by linarith⟩
  have hsmall : Metric.closedBall a b.rOut ⊆ A.target :=
    (Metric.closedBall_subset_ball (show b.rOut < r by dsimp [b]; linarith)).trans hball
  let g := A.target.indicator (fun x => b x • f x)
  have hsv (x : V) (_ : x ∈ A.target) (hx : x ∉ Metric.closedBall a b.rOut) :
      b x • f x = 0 := by rw [b.zero_of_le_dist (le_of_not_ge hx),zero_smul]
  obtain ⟨hg,hc,ht⟩ := chartTest_zeroExtension A.hol.1 (isCompact_closedBall a b.rOut) hsmall
    (b.contDiff.contDiffOn.smul hf) hsv
  refine ⟨g,hg,hc,ht.trans hsmall,?_⟩
  filter_upwards [b.eventuallyEq_one, A.hol.1.mem_nhds ha] with x hx hU
  intro v
  rw [dbar_localTopPrimitive (f := g) hg hc]
  simp only [g,indicator_of_mem hU,hx,Pi.one_apply,one_smul]

end
end OMA.FermatFourfold.Pham.Martinelli
