import HodgeFermatGlobalResidueClosed
import HodgeFermatResidueTopCoefficient

/-! # A local test for failure of closedness of the raw (3,1) component

If the raw component passed the official test, subtracting it from the
closed mixed residue would give a closed (4,0) form. Its local coefficient
must therefore have a complex derivative at each regular point.
-/
namespace OMA.FermatFourfold.Pham.GlobalResidue
open OMA.S_wp_hodge_conjecture Filter
open scoped Topology
noncomputable section
attribute [local irreducible] mixed form correction TopCoefficient.volume

theorem coefficient_holomorphic_of_test
    (ht : OffDiagonalTest cubic 4 2 form)
    {U : Set (HChartSpace 4)} {g : HChartSpace 4 → V} (hg : HolLiftInto cubic U g)
    {u : HChartSpace 4} (hu : u ∈ U)
    (hg₂ : ContDiffAt ℝ 2 (fun t => projPt (g t)) u)
    {f : HChartSpace 4 → ℂ} (hf : DifferentiableAt ℝ f u)
    (hcoef : (fun t => (correction (projPt (g t))).compContinuousLinearMap
        (fderiv ℝ (fun t' => projPt (g t')) t)) =ᶠ[𝓝 u]
      fun t => f t • TopCoefficient.volume.restrictScalars ℝ) :
    DifferentiableAt ℂ f u := by
  let G := fun t => projPt (g t)
  let p := G u
  have hsum : extDeriv mixed p = extDeriv form p + extDeriv correction p := by
    unfold mixed
    exact extDeriv_add ((form_smooth 1).differentiable (by simp) p)
      ((correction_smooth 1).differentiable (by simp) p)
  obtain ⟨a,b,_,_,htest⟩ := ht.2
  have hform := (htest U g hg u hu).1
  apply TopCoefficient.differentiableAt_of_volume_closed hf
  rw [← hcoef.extDeriv_eq,extDeriv_pullback ((correction_smooth 1).differentiable (by simp) _) hg₂ (by simp)]
  apply ContinuousAlternatingMap.ext
  intro v
  have hm := mixed_tangentially_closed hg hu v
  change extDeriv mixed p (fun i => fderiv ℝ G u (v i)) = 0 at hm
  rw [hsum,ContinuousAlternatingMap.add_apply,hform v,zero_add] at hm
  exact hm

theorem not_form_offDiagonal_of_nonholomorphic_coefficient
    {U : Set (HChartSpace 4)} {g : HChartSpace 4 → V} (hg : HolLiftInto cubic U g)
    {u : HChartSpace 4} (hu : u ∈ U)
    (hg₂ : ContDiffAt ℝ 2 (fun t => projPt (g t)) u)
    {f : HChartSpace 4 → ℂ} (hf : DifferentiableAt ℝ f u)
    (hcoef : (fun t => (correction (projPt (g t))).compContinuousLinearMap
        (fderiv ℝ (fun t' => projPt (g t')) t)) =ᶠ[𝓝 u]
      fun t => f t • TopCoefficient.volume.restrictScalars ℝ)
    (hn : ¬ DifferentiableAt ℂ f u) :
    ¬ OffDiagonalTest cubic 4 2 form :=
  fun ht => hn (coefficient_holomorphic_of_test ht hg hu hg₂ hf hcoef)

end
end OMA.FermatFourfold.Pham.GlobalResidue
