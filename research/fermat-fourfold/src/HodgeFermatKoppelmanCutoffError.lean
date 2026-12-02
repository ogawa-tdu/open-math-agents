import HodgeFermatKoppelmanFlux

/-! Comparing moving test functions with their values at the source.
Multilinearity absorbs the moving scalar into one of the three tangent
directions of the chart kernel. Its annular limit freezes this scalar. -/
namespace OMA.FermatFourfold.Pham.KoppelmanOff
open ResidueCharts KoppelmanGram KoppelmanLeray Martinelli MeasureTheory Filter Metric
open scoped Topology ContDiff
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

private def unitBump : ContDiffBump (0 : V) := ⟨1,2, by norm_num, by norm_num⟩

def fluxCutoff (v : V) : ℂ := unitBump v

theorem fluxCutoff_contDiff (n : ℕ∞) : ContDiff ℝ n fluxCutoff :=
  Complex.ofRealCLM.contDiff.comp unitBump.contDiff

theorem fluxCutoff_compact : HasCompactSupport fluxCutoff :=
  unitBump.hasCompactSupport.comp_left Complex.ofReal_zero

theorem fluxCutoff_one {v : V} (hv : v ∈ closedBall 0 1) : fluxCutoff v = 1 := by
  simp [fluxCutoff, unitBump.one_of_mem_closedBall hv]

theorem fluxCutoff_zero {v : V} (hv : v ∉ ball 0 2) : fluxCutoff v = 0 := by
  have h : unitBump.rOut ≤ dist v 0 := le_of_not_gt hv
  simp [fluxCutoff, unitBump.zero_of_le_dist h]

theorem fluxCutoff_norm_le_one (v : V) : ‖fluxCutoff v‖ ≤ 1 := by
  simpa [fluxCutoff, Real.norm_of_nonneg unitBump.nonneg] using (unitBump.le_one (x := v))

/-- Removing a shrinking ball preserves the integral of every integrable
coefficient. Pointwise convergence is needed only away from the center. -/
theorem fluxCutoff_bulk_limit (x : V) {g : V → ℂ} (hg : Integrable g) :
    Tendsto (fun t : ℝ => ∫ y : V, (1 - fluxCutoff (t⁻¹ • (y-x))) * g y)
      (𝓝[>] 0) (𝓝 (∫ y : V, g y)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun y => 2 * ‖g y‖)
  · apply Eventually.of_forall
    intro t
    have hline : Continuous (fun y : V => t⁻¹ • (y-x)) := by fun_prop
    have hc : Continuous (fun y : V => fluxCutoff (t⁻¹ • (y-x))) :=
      (fluxCutoff_contDiff 1).continuous.comp hline
    exact (continuous_const.sub hc).aestronglyMeasurable.mul hg.aestronglyMeasurable
  · apply Eventually.of_forall
    intro t
    apply Eventually.of_forall
    intro y
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    calc _ ≤ ‖(1:ℂ)‖ + ‖fluxCutoff (t⁻¹ • (y-x))‖ := norm_sub_le _ _
         _ ≤ 2 := by linarith [norm_one (α := ℂ), fluxCutoff_norm_le_one (t⁻¹ • (y-x))]
  · exact hg.norm.const_mul 2
  · filter_upwards [volume.ae_ne x] with y hne
    have hd : 0 < ‖y - x‖ / 2 := half_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hd)] with t ht hlt
    have ht' : 0 < t := ht
    have hlt' : t < ‖y - x‖ / 2 := hlt
    have hν : t⁻¹ • (y-x) ∉ ball (0 : V) 2 := by
      rw [mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht'.le),
        inv_mul_eq_div]
      exact not_lt.mpr ((le_div_iff₀ ht').mpr (by linarith))
    simp [fluxCutoff_zero hν]

theorem fluxCutoff_wirtinger_off (L : V ≃L[ℂ] V) (v : V) (hv : v ∉ unitAnnulus) (i : Fin 4) :
    wirtinger (fluxCutoff ∘ L.symm) (L v) i = 0 := by
  have he : ∃ c : ℂ, fluxCutoff =ᶠ[𝓝 v] fun _ => c := by
    by_cases h : v ∈ closedBall 0 2
    · have hv' : v ∈ ball (0:V) 1 := by_contra fun hn => hv ⟨h, hn⟩
      refine ⟨1,?_⟩
      filter_upwards [isOpen_ball.mem_nhds hv'] with z hz
      exact fluxCutoff_one (ball_subset_closedBall hz)
    · refine ⟨0,?_⟩
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds h] with y hy
      exact fluxCutoff_zero (fun h' => hy (ball_subset_closedBall h'))
  obtain ⟨c,he⟩ := he
  have ht : Tendsto L.symm (𝓝 (L v)) (𝓝 v) := by
    simpa only [L.symm_apply_apply] using (L.symm.continuous.continuousAt (x := L v)).tendsto
  have hd := (he.comp_tendsto ht).fderiv_eq (𝕜 := ℝ)
  change fderiv ℝ (fluxCutoff ∘ L.symm) (L v) = fderiv ℝ (fun _ : V => c) (L v) at hd
  simp [wirtinger, hd]

private theorem profile_update_zero (k : Fin 6) (w z d : Homogeneous)
    (u : Fin 3 → Homogeneous) (c : ℂ) :
    profileNumerator k w z d (Function.update u 0 (c • u 0)) = c * profileNumerator k w z d u := by
  let M := (numerator (affineRow k (Hefer.Projective.weightedHefer w z))
    (affineNumerator k w d)).compContinuousLinearMap (affineNumerator k w)
  change M (Function.update u 0 (c • u 0)) = c * M u
  rw [M.map_update_smul, Function.update_eq_self, smul_eq_mul]

/-- A differentiable moving test multiplies the weak limit by its value
at the source, for every fixed triple and every continuous annular weight. -/
theorem lerayChartForm_moving_test (A : ProjectiveChart) {x : V} (hx : x ∈ A.target)
    (b : Fin 3 → V) {ψ : V → ℂ} (hψ : ContinuousOn ψ unitAnnulus)
    {f : V → ℂ} (hf : Differentiable ℝ f) {a : ℂ}
    (ha : Tendsto (fun t : ℂ => ∫ v in unitAnnulus, ψ v * (((‖t‖ : ℂ)^8 / star t) *
      lerayChartForm A A x (x+t • v) b)) (𝓝[≠] 0) (𝓝 a)) :
    Tendsto (fun t : ℂ => ∫ v in unitAnnulus, f (x+t • v) * (ψ v *
      (((‖t‖ : ℂ)^8 / star t) * lerayChartForm A A x (x+t • v) b)))
      (𝓝[≠] 0) (𝓝 (f x * a)) := by
  let U (y : V) (i : Fin 3) := star (fderiv ℝ A.lift y (b i))
  let T (y : V) := Function.update (U y) 0 (f y • U y 0)
  have hU (y : V) (hy : y ∈ A.target) (i : Fin 3) : DifferentiableAt ℝ (fun s => U s i) y := by
    have hd := ((lift_smoothAt A hy 2).fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
    exact (hd.clm_apply (differentiableAt_const (c := b i))).star
  have hT (y : V) (hy : y ∈ A.target) (i : Fin 3) : DifferentiableAt ℝ (fun s => T s i) y := by
    by_cases hi : i = 0
    · subst i; simpa [T] using (hf y).smul (hU y hy 0)
    · simpa [T, hi] using hU y hy i
  let w := A.lift x
  let c := -6 * residueFactor A x
  let S := fderiv ℂ A.lift x
  let P (v : V) := (c * ψ v) * (profileNumerator A.pivot w w (star (S v)) (U x) /
    (gram w (S v) : ℂ)^4)
  let scale (t : ℂ) := (‖t‖ : ℂ)^8 / star t
  let K (y : V) := polarizedKernel A.pivot w (A.lift y) (star (A.lift y))
  have base := kernel_annulus_limit A hx hU (ψ := fun v => c * ψ v) (continuousOn_const.mul hψ)
  have mov := kernel_annulus_limit A hx hT (ψ := fun v => c * ψ v) (continuousOn_const.mul hψ)
  have hform (y : V) : lerayChartForm A A x y b = c * K y (U y) := rfl
  have hb : Tendsto (fun t : ℂ => ∫ v in unitAnnulus, ψ v * (scale t * lerayChartForm A A x (x+t • v) b))
      (𝓝[≠] 0) (𝓝 (∫ v in unitAnnulus, P v)) := by
    apply base.congr
    intro t
    apply integral_congr_ae
    refine .of_forall fun v => ?_
    let y := x+t • v
    change c * ψ v * (scale t * K y (U y)) = ψ v * (scale t * lerayChartForm A A x y b)
    rw [hform]
    ring
  have hP := tendsto_nhds_unique hb ha
  rw [← hP, ← integral_const_mul]
  have hright (v : V) : (c * ψ v) * (profileNumerator A.pivot w w (star (S v)) (T x) /
      (gram w (S v) : ℂ)^4) = f x * P v := by
    simp only [T, profile_update_zero, P]
    ring
  change Tendsto (fun t : ℂ => ∫ v in unitAnnulus, (c * ψ v) *
    (scale t * K (x+t • v) (T (x+t • v)))) _
    (𝓝 (∫ v in unitAnnulus, (c * ψ v) * (profileNumerator A.pivot w w (star (S v)) (T x) /
      (gram w (S v) : ℂ)^4))) at mov
  simp_rw [hright] at mov
  apply mov.congr
  intro t
  apply integral_congr_ae
  refine .of_forall fun v => ?_
  let y := x+t • v
  change (c * ψ v) * (scale t * K y (Function.update (U y) 0 (f y • U y 0))) =
    f y * (ψ v * (scale t * lerayChartForm A A x y b))
  rw [(K y).map_update_smul, Function.update_eq_self, smul_eq_mul, hform]
  ring

theorem lerayChartForm_weighted_cutoff_flux (A : ProjectiveChart) {x : V} (hx : x ∈ A.target)
    {χ : V → ℂ} (hχ : ContDiff ℝ 1 χ) (hs : HasCompactSupport χ)
    (hcut : ∀ v ∉ unitAnnulus, ∀ i, wirtinger (χ ∘ (tangentFrame A hx).symm) (tangentFrame A hx v) i = 0)
    {f : V → ℂ} (hf : Differentiable ℝ f) :
    let L := tangentFrame A hx
    Tendsto (fun t : ℂ => ∑ i, ∫ v in unitAnnulus, f (x+t • v) *
      (((star L.toContinuousLinearMap.det / (Real.pi : ℂ)^4) * wirtinger (χ ∘ L.symm) (L v) i) *
      (((‖t‖ : ℂ)^8 / star t) * lerayChartForm A A x (x+t • v) (fluxTriple L i))))
      (𝓝[≠] 0) (𝓝 (f x * χ 0)) := by
  let L := tangentFrame A hx
  let ψ (i : Fin 4) (v : V) := (star L.toContinuousLinearMap.det / (Real.pi : ℂ)^4) *
    wirtinger (χ ∘ L.symm) (L v) i
  have hC (i : Fin 4) : ContinuousOn (ψ i) unitAnnulus :=
    (continuous_const.mul ((wirtinger_continuous
      (hχ.comp (L.symm.toContinuousLinearMap.restrictScalars ℝ).contDiff) i).comp L.continuous)).continuousOn
  have hi (i : Fin 4) := lerayChartForm_annulus_limit A hx (fluxTriple L i) (hC i)
  have hm (i : Fin 4) := lerayChartForm_moving_test A hx (fluxTriple L i) (hC i) hf (hi i)
  have hsum := tendsto_nhds_unique (tendsto_finsetSum Finset.univ fun i _ => hi i)
    (lerayChartForm_cutoff_flux A hx hχ hs hcut)
  rw [← hsum, Finset.mul_sum]
  exact tendsto_finsetSum Finset.univ fun i _ => hm i

theorem lerayChartForm_test_flux (A : ProjectiveChart) {x : V} (hx : x ∈ A.target)
    {f : V → ℂ} (hf : Differentiable ℝ f) :
    let L := tangentFrame A hx
    Tendsto (fun t : ℂ => ∑ i, ∫ v in unitAnnulus, f (x+t • v) *
      (((star L.toContinuousLinearMap.det / (Real.pi : ℂ)^4) * wirtinger (fluxCutoff ∘ L.symm) (L v) i) *
      (((‖t‖ : ℂ)^8 / star t) * lerayChartForm A A x (x+t • v) (fluxTriple L i))))
      (𝓝[≠] 0) (𝓝 (f x)) := by
  have h₁ : fluxCutoff 0 = 1 := fluxCutoff_one (mem_closedBall_self (by norm_num))
  simpa only [h₁,mul_one] using lerayChartForm_weighted_cutoff_flux A hx (fluxCutoff_contDiff 1)
    fluxCutoff_compact (fluxCutoff_wirtinger_off _) hf

end
end OMA.FermatFourfold.Pham.KoppelmanOff
