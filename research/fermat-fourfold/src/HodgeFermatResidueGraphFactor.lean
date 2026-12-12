import HodgeFermatResiduePotentialTest
import HodgeFermatMartinelliAtlas

/-! Factor holomorphic lifts through a true four-coordinate Fermat graph
chart, also for the five-parameter normalized charts of the residue. -/
namespace OMA.FermatFourfold.Pham.GlobalResidue
open OMA.S_wp_hodge_conjecture OMA.HolomorphicSurface ClosedChart ResidueCharts Filter Set
open scoped Topology
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 4096

theorem exists_graph_factor {d : ℕ} {U : Set (HChartSpace d)} {g : HChartSpace d → V}
    (hg : HolLiftInto cubic U g) {u : HChartSpace d} (hu : u ∈ U) :
    ∃ (A : ProjectiveChart) (f : HChartSpace d → HChartSpace 4),
      f u ∈ A.target ∧ DifferentiableAt ℂ f u ∧
        A.point ∘ f =ᶠ[𝓝 u] fun t => projPt (g t) := by
  let G (t : HChartSpace d) := projPt (g t)
  let p : cubic := ⟨G u,(hg.2.2 u hu).2⟩
  obtain ⟨A,hA⟩ := exists_projectiveChart p
  have ha : p ∈ A.source := hA
  let f (t : HChartSpace d) (k : Fin 4) := g t (A.pivot.succAbove (A.solved.succAbove k)) / g t A.pivot
  have hD := (hg.2.1 u hu).differentiableAt (hg.1.mem_nhds hu)
  have hG : ContinuousAt G u := (differentiableAt_projPt (hg.2.2 u hu).1).continuousAt.comp hD.continuousAt
  have hp : g u A.pivot ≠ 0 := (diag_iff A.pivot (hg.2.2 u hu).1).mp ha.1
  have hf : DifferentiableAt ℂ f u := by
    apply differentiableAt_pi.mpr
    intro k
    let i := A.pivot.succAbove (A.solved.succAbove k)
    change DifferentiableAt ℂ (fun t : HChartSpace d => g t i / g t A.pivot) u
    have hv (j : Fin 6) : DifferentiableAt ℂ (fun t : HChartSpace d => g t j) u :=
      differentiableAt_pi.mp hD j
    simp only [div_eq_mul_inv]
    exact (hv i).mul ((hv A.pivot).inv hp)
  have hcoord (t : HChartSpace d) (hn : g t A.pivot ≠ 0) : A.coord (G t) = f t := by
    funext k
    exact ProjectiveChart.normalized_proj (g t) hn _
  have hdiag : ∀ᶠ t in 𝓝 u, G t (A.pivot,A.pivot) ≠ 0 :=
    ((continuous_apply _).continuousAt.comp hG).eventually_ne ha.1
  let Q := cubeChart A.branch A.branch_ne
  have hbranch : ∀ᶠ t in 𝓝 u, ResidueCharts.normalized A.pivot (G t) (A.pivot.succAbove A.solved) ∈ Q.source ∩ {0}ᶜ :=
    ((continuous_apply _).continuousAt.comp ((ResidueCharts.normalized_diff A.pivot (x := G u) ha.1).continuousAt.comp (f := G) hG))
      ((Q.open_source.inter isClosed_singleton.isOpen_compl).mem_nhds ha.2)
  have ht : f u ∈ A.target := by
    rw [← hcoord u hp]
    exact A.coord_mem (x := p) ha
  refine ⟨A,f,ht,hf,?_⟩
  filter_upwards [hg.1.mem_nhds hu,hdiag,hbranch] with t ht hp' hb
  let q : cubic := ⟨G t,(hg.2.2 t ht).2⟩
  have hq : q ∈ A.source := ⟨hp',hb⟩
  exact (congrArg A.point (hcoord t ((diag_iff A.pivot (hg.2.2 t ht).1).mp hp')).symm).trans (A.point_coord (x := q) hq)

/-- Holomorphic homogeneous coordinates for the old residue phase charts,
whose five affine parameters contain one redundant direction. -/
theorem normalizedChart_hol (σ : Equiv.Perm (Fin 6)) :
    HolLiftInto cubic (level ⁻¹' Complex.slitPlane) (pack σ ∘ retract) := by
  refine ⟨Complex.isOpen_slitPlane.preimage (level_smooth 1).continuous,?_,?_⟩
  · intro y hy
    have hroot := (Complex.hasStrictDerivAt_cpow_const (c := (3:ℂ)⁻¹) hy).hasDerivAt.differentiableAt
    have hn : cubeRoot (level y) ≠ 0 := by
      intro he
      exact Complex.slitPlane_ne_zero hy (by rw [← cubeRoot_cube (level y),he,zero_pow (by decide : 3 ≠ 0)])
    have dr : DifferentiableAt ℂ retract y :=
      ((hroot.comp y (level_derivative y).differentiableAt).inv hn).smul differentiableAt_id
    have dp : DifferentiableAt ℂ chartLift (retract y) := by
      apply differentiableAt_pi.mpr
      intro i
      induction i using Fin.lastCases with
      | last => simpa only [chartLift,Fin.snoc_last] using (differentiableAt_const (𝕜 := ℂ) (x := retract y) (-1:ℂ))
      | cast i => simpa only [chartLift,Fin.snoc_castSucc] using (differentiableAt_apply i (retract y) (𝕜 := ℂ))
    exact (((reindex σ).differentiableAt.comp _ dp).comp y dr).differentiableWithinAt
  · intro y hy
    exact ⟨pack_ne _ _,param_mem _ (Complex.slitPlane_ne_zero hy)⟩

theorem exists_normalizedChart_graph (σ : Equiv.Perm (Fin 6)) {y : W} (hy : level y ∈ Complex.slitPlane) :
    ∃ (A : ProjectiveChart) (f : W → HChartSpace 4), f y ∈ A.target ∧ DifferentiableAt ℂ f y ∧
      (A.point ∘ f) =ᶠ[𝓝 y] param σ :=
  exists_graph_factor (normalizedChart_hol σ) hy

end
end OMA.FermatFourfold.Pham.GlobalResidue
