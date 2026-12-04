import HodgeFermatGlobalResidueClosed
import HodgeFermatResiduePotentialRotation

/-! # A six-chart potential equation for a pure hyperplane-complement residue

The (4,0) projection of the derivative of a (3,0) potential can be read
from simultaneous rotation by i. Solving the equation on the six projective
pivot charts suffices for the official test on all holomorphic lifts.
-/
namespace OMA.FermatFourfold.Pham.GlobalResidue
open OMA.S_wp_hodge_conjecture OMA.HolomorphicSurface ClosedChart Filter
open scoped Topology
noncomputable section
set_option maxRecDepth 4096

def chartPull {k : ℕ} (σ : Equiv.Perm (Fin 6)) (A : AmbientForm (HSpace 5) k) : AmbientForm W k :=
  fun y => (A (param σ y)).compContinuousLinearMap (fderiv ℝ (param σ) y)

def swapChart (j : Fin 6) : Equiv.Perm (Fin 6) := Equiv.swap j (Fin.last 5)

/-- A (3,0) potential on the six projective charts with prescribed (4,0)
derivative. Both conditions are equations of concrete forms on open subsets of ℂ⁵. -/
structure ChartPotential (B : AmbientForm (HSpace 5) 3) : Prop where
  smooth : ∀ r : ℕ, ContDiff ℝ r B
  pure : ∀ j y, level y ∈ Complex.slitPlane → ∀ (a : ℂ) (v : Fin 3 → W),
    chartPull (swapChart j) B y (fun i => a • v i) = a^3 * chartPull (swapChart j) B y v
  derivative : ∀ j y, level y ∈ Complex.slitPlane → ∀ v : Fin 4 → W,
    (chartPull (swapChart j) (extDeriv B) y v +
      chartPull (swapChart j) (extDeriv B) y (fun i => Complex.I • v i)) / 2 =
      chartPull (swapChart j) correction y v

private theorem d_smooth {B : AmbientForm (HSpace 5) 3} (hB : ChartPotential B) (r : ℕ) :
    ContDiff ℝ r (extDeriv B) := by
  change ContDiff ℝ r ((ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (HSpace 5) ℂ) ∘ fderiv ℝ B)
  exact (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (HSpace 5) ℂ).contDiff.comp
    ((hB.smooth (r+1)).fderiv_right (m := r) (by simp))

private theorem pull_d {B : AmbientForm (HSpace 5) 3} (hB : ChartPotential B)
    (σ : Equiv.Perm (Fin 6)) {y : W} (hy : level y ∈ Complex.slitPlane) :
    extDeriv (chartPull σ B) y = chartPull σ (extDeriv B) y :=
  extDeriv_pullback ((hB.smooth 1).differentiable (by simp) _) (param_smoothAt σ 2 hy) (by simp)

private theorem chart_rotation {B : AmbientForm (HSpace 5) 3} (hB : ChartPotential B)
    (j : Fin 6) {y : W} (hy : level y ∈ Complex.slitPlane) (a : ℂ) (v : Fin 4 → W) :
    chartPull (swapChart j) (extDeriv B) y (fun i => a • v i) -
      a^3 * star a * chartPull (swapChart j) (extDeriv B) y v =
      (a^4 - a^3 * star a) * chartPull (swapChart j) correction y v := by
  let σ := swapChart j
  have h₂ := param_smoothAt σ 2 hy
  have hd : DifferentiableAt ℝ (chartPull σ B) y :=
    (((hB.smooth 1).differentiable (by simp) _).comp y (h₂.differentiableAt (by simp))).continuousAlternatingMapCompContinuousLinearMap
      ((h₂.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp))
  have hU : IsOpen (level ⁻¹' Complex.slitPlane) := Complex.isOpen_slitPlane.preimage (level_smooth 1).continuous
  have h := PotentialRotation.extDeriv_rotation_sub (U := level ⁻¹' Complex.slitPlane) hU hy hd
    (fun t ht => hB.pure j t ht) a v
  rw [pull_d hB σ hy,hB.derivative j y hy v] at h
  exact h

private def ratio (σ : Equiv.Perm (Fin 6)) (z : V) (i : Fin 5) : ℂ :=
  -z (σ.symm i.castSucc) / z (σ.symm (Fin.last 5))

private theorem ratio_proj (σ : Equiv.Perm (Fin 6)) (z : V) (hj : z (σ.symm (Fin.last 5)) ≠ 0) :
    read σ (projPt z) = ratio σ z := by
  have hz : z ≠ 0 := fun e => hj (congrFun e _)
  have hs : star (z (σ.symm (Fin.last 5))) ≠ 0 := by simpa using hj
  funext i
  simp only [ClosedChart.read,ratio,projPt]
  field_simp [hj,hs,projPt_den_ne_zero hz]
  rw [mul_div_cancel_right₀ _ (projPt_den_ne_zero hz)]

private theorem pivot_ne (σ : Equiv.Perm (Fin 6)) (z : V) (hj : z (σ.symm (Fin.last 5)) ≠ 0) :
    pivot σ (projPt z) ≠ 0 := by
  exact div_ne_zero (mul_ne_zero hj (by simpa using hj))
    (projPt_den_ne_zero (fun e => hj (congrFun e _)))

private theorem ratio_diff (σ : Equiv.Perm (Fin 6)) (z : V) (hj : z (σ.symm (Fin.last 5)) ≠ 0) :
    DifferentiableAt ℂ (ratio σ) z := by
  apply differentiableAt_pi.mpr
  intro i
  change DifferentiableAt ℂ (fun w : V => -w (σ.symm i.castSucc) / w (σ.symm (Fin.last 5))) z
  simp only [div_eq_mul_inv]
  have dc (k : Fin 6) : ContDiffAt ℂ 1 (fun w : V => w k) z :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 6 => ℂ) k).contDiff.contDiffAt
  exact ((dc (σ.symm i.castSucc)).neg.mul ((dc (σ.symm (Fin.last 5))).fun_inv hj)).differentiableAt (by simp)

/-- Any official holomorphic lift factors locally through one of the six
charts by an explicitly holomorphic change of parameters. -/
theorem exists_chart_factor {d : ℕ} {U : Set (HChartSpace d)} {g : HChartSpace d → V}
    (hg : HolLiftInto cubic U g) {u : HChartSpace d} (hu : u ∈ U) :
    ∃ (j : Fin 6) (f : HChartSpace d → W), DifferentiableAt ℂ f u ∧
      level (f u) ∈ Complex.slitPlane ∧
      (param (swapChart j) ∘ f) =ᶠ[𝓝 u] fun t => projPt (g t) := by
  obtain ⟨j,hj⟩ : ∃ j, g u j ≠ 0 := by
    by_contra! h
    exact (hg.2.2 u hu).1 (funext h)
  let σ := swapChart j
  have hk : σ.symm (Fin.last 5) = j := by simp [σ,swapChart]
  have hn : g u (σ.symm (Fin.last 5)) ≠ 0 := hk ▸ hj
  have hG := (hg.2.1 u hu).differentiableAt (hg.1.mem_nhds hu)
  let f := ratio σ ∘ g
  have hf := (ratio_diff σ _ hn).comp u hG
  have hlocal : ∀ᶠ t in 𝓝 u, g t (σ.symm (Fin.last 5)) ≠ 0 :=
    ((continuous_apply (σ.symm (Fin.last 5))).continuousAt.comp hG.continuousAt).eventually_ne hn
  have hx (t : HChartSpace d) (ht : t ∈ U) (hn' : g t (σ.symm (Fin.last 5)) ≠ 0) :
      level (f t) = 1 ∧ param σ (f t) = projPt (g t) := by
    simpa only [f,Function.comp_apply,← ratio_proj σ (g t) hn'] using
      read_fixed σ (hg.2.2 t ht).2 (pivot_ne σ (g t) hn')
  refine ⟨j,f,hf,(hx u hu hn).1 ▸ Complex.one_mem_slitPlane,?_⟩
  filter_upwards [hg.1.mem_nhds hu,hlocal] with t ht hn'
  exact (hx t ht hn').2

attribute [local irreducible] mixed form correction chartPull

private theorem lift_rotation {B : AmbientForm (HSpace 5) 3} (hB : ChartPotential B)
    {d : ℕ} {U : Set (HChartSpace d)} {g : HChartSpace d → V}
    (hg : HolLiftInto cubic U g) {u : HChartSpace d} (hu : u ∈ U) (a : ℂ) (v : Fin 4 → HChartSpace d) :
    let G := fun t => projPt (g t)
    let D := fderiv ℝ G u
    extDeriv B (G u) (fun i => D (a • v i)) - a^3 * star a * extDeriv B (G u) (fun i => D (v i)) =
      (a^4 - a^3 * star a) * correction (G u) (fun i => D (v i)) := by
  obtain ⟨j,f,hf,hy,he⟩ := exists_chart_factor hg hu
  let σ := swapChart j
  have hp := (param_smoothAt σ 1 hy).differentiableAt (by simp)
  have hd := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp u hp (hf.restrictScalars ℝ),(hf.hasFDerivAt.restrictScalars ℝ).fderiv] at hd
  dsimp only
  have hpnt : param σ (f u) = projPt (g u) := he.self_of_nhds
  rw [← hpnt,← hd]
  change extDeriv B (param σ (f u)) (fun i => fderiv ℝ (param σ) (f u) (fderiv ℂ f u (a • v i))) -
    a^3 * star a * extDeriv B (param σ (f u)) (fun i => fderiv ℝ (param σ) (f u) (fderiv ℂ f u (v i))) = _
  simp only [map_smul]
  have H := chart_rotation hB j hy a (fun i => fderiv ℂ f u (v i))
  unfold chartPull at H
  exact H

private theorem subtract_components {s r F C D D' : ℂ}
    (h : D' - s * D = (r - s) * C) : s * F + r * C - D' = s * (F + C - D) := by
  linear_combination -h

theorem corrected_type {B : AmbientForm (HSpace 5) 3} (hB : ChartPotential B)
    {d : ℕ} {U : Set (HChartSpace d)} {g : HChartSpace d → V}
    (hg : HolLiftInto cubic U g) {u : HChartSpace d} (hu : u ∈ U) (a : ℂ) (v : Fin 4 → HChartSpace d) :
    let G := fun t => projPt (g t)
    let D := fderiv ℝ G u
    (mixed - extDeriv B) (G u) (fun i => D (a • v i)) =
      (a^3 * (star a)^1) * (mixed - extDeriv B) (G u) (fun i => D (v i)) := by
  have h := lift_rotation hB hg hu a v
  dsimp only at h ⊢
  simp only [Pi.sub_apply,ContinuousAlternatingMap.sub_apply,mixed,Pi.add_apply,
    ContinuousAlternatingMap.add_apply,form_type hg hu,correction_type hg hu,pow_one]
  exact subtract_components h

/-- The potential equation suffices for a globally smooth official closed
(3,1) test, with its type verified on arbitrary official holomorphic lifts. -/
theorem corrected_offDiagonal {B : AmbientForm (HSpace 5) 3} (hB : ChartPotential B) :
    OffDiagonalTest cubic 4 2 (mixed - extDeriv B) := by
  refine ⟨fun r => (mixed_smooth r).sub (d_smooth hB r),3,1,by decide,by decide,?_⟩
  intro U g hg u hu
  refine ⟨?_,fun a _ v => corrected_type hB hg hu a v⟩
  intro v
  let p := projPt (g u)
  have hmd := (mixed_smooth 1).differentiable (by decide) p
  have hbd := (d_smooth hB 1).differentiable (by decide) p
  have hdd : extDeriv (mixed - extDeriv B) p = extDeriv mixed p := by
    rw [extDeriv,fderiv_sub hmd hbd]
    change (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (HSpace 5) ℂ)
      (fderiv ℝ mixed p - fderiv ℝ (extDeriv B) p) = _
    rw [map_sub]
    change extDeriv mixed p - extDeriv (extDeriv B) p = _
    rw [extDeriv_extDeriv_apply (hB.smooth 2).contDiffAt (by simp),sub_zero]
  change extDeriv (mixed - extDeriv B) p _ = 0
  rw [hdd]
  exact mixed_tangentially_closed hg hu v

end
end OMA.FermatFourfold.Pham.GlobalResidue
