import HPLVertex

/-! Away from the vertex, an immersed projective chart lifts to an
immersed chart of the affine cone. Projectivization detects the chart
directions, and multiplication by the nonzero lift detects the radial one. -/
noncomputable section
namespace OMA.HodgeLelong
open OMA.S_wp_hodge_conjecture OMA.HodgeFiniteness
open Set Filter
open scoped Topology

theorem cone_imm {n e : ℕ} {Z : Set (HSpace n)} {U : Set (HChartSpace e)}
    {g : HChartSpace e → HomVec n} (hg : HolLiftInto Z U g) (u : HChartSpace e) (hu : u ∈ U)
    (inj : Function.Injective (fderiv ℝ (fun t => projPt (g t)) u)) (c : ℂ) (hc : c ≠ 0) :
    Function.Injective (fderiv ℂ (fun p : ℂ × HChartSpace e => p.1 • g p.2) (c,u)) := by
  let F := fun p : ℂ × HChartSpace e => p.1 • g p.2
  let G := fun t => projPt (g t)
  let S := ContinuousLinearMap.snd ℝ ℂ (HChartSpace e)
  have hn := (hg.2.2 _ hu).1
  have dg := hg.2.1.differentiableAt (hg.1.mem_nhds hu)
  have d₁ : DifferentiableAt ℂ (fun p : ℂ × HChartSpace e => p.1) (c,u) :=
    (ContinuousLinearMap.fst ℂ ℂ (HChartSpace e)).differentiableAt
  have d₂ : DifferentiableAt ℂ (fun p : ℂ × HChartSpace e => g p.2) (c,u) :=
    dg.comp (c,u) (ContinuousLinearMap.snd ℂ ℂ (HChartSpace e)).differentiableAt
  have dF : DifferentiableAt ℂ F (c,u) := d₁.smul d₂
  have dG : DifferentiableAt ℝ G u :=
    ((chart_smooth hg 1).contDiffAt (hg.1.mem_nhds hu)).differentiableAt (by simp)
  have dp : DifferentiableAt ℝ projPt (F (c,u)) :=
    (proj_smoothAt 1 (smul_ne_zero hc hn)).differentiableAt (by simp)
  have eq : projPt ∘ F =ᶠ[𝓝 (c,u)] G ∘ S := by
    have near : ∀ᶠ p : ℂ × HChartSpace e in 𝓝 (c,u), p.1 ≠ 0 :=
      continuous_fst.continuousAt.eventually_ne hc
    filter_upwards [near] with p hp using OMA.ProjectorCells.projector_scale p.1 hp (g p.2)
  have left := dp.hasFDerivAt.comp (c,u) (dF.hasFDerivAt.restrictScalars ℝ)
  have right := dG.hasFDerivAt.comp (c,u) S.hasFDerivAt
  have same := left.unique (right.congr_of_eventuallyEq eq)
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨a,v⟩ h
  change fderiv ℂ F (c,u) (a,v) = 0 at h
  have hv : v = 0 := by
    apply inj
    have e : fderiv ℝ projPt (F (c,u)) (fderiv ℂ F (c,u) (a,v)) = fderiv ℝ G u v :=
      DFunLike.congr_fun same (a,v)
    rw [h,map_zero] at e
    rw [map_zero]
    exact e.symm
  subst v
  let B := (ContinuousLinearMap.id ℂ ℂ).smulRight (g u)
  have d := dF.hasFDerivAt.comp c (hasFDerivAt_prodMk_left (𝕜 := ℂ) c u)
  have ha : fderiv ℂ F (c,u) (a,0) = a • g u := DFunLike.congr_fun (d.unique B.hasFDerivAt) a
  rw [ha] at h
  rw [(smul_eq_zero.mp h).resolve_right hn]
  rfl

end OMA.HodgeLelong
