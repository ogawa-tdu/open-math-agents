import HodgeFermatKoppelmanSingularity

/-! Local diagonal order of the rational determinant, with either the source
or the target varying in an actual four-complex-dimensional Fermat chart. -/
namespace OMA.FermatFourfold.Pham.KoppelmanOff
open ResidueCharts Filter Martinelli MeasureTheory Set Metric
open scoped Topology
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

private def cleared (k : Fin 6) (w z : Homogeneous) (u : Fin 3 → Homogeneous) : ℂ :=
  determinant (Fin.cons (affineRow k (Hefer.Projective.weightedHefer w z))
    (Fin.cons (affineNumerator k w (star z - star w)) (fun i => affineNumerator k w (u i))))

private theorem cleared_self (k : Fin 6) (w : Homogeneous) (u : Fin 3 → Homogeneous) :
    cleared k w w u = 0 := by
  change numerator _ (affineNumerator k w (star w - star w)) _ = _
  simp

private theorem ordinary_eq_cleared (k : Fin 6) (w z : Homogeneous) (u : Fin 3 → Homogeneous) :
    polarizedKernel k w z (star z) u = cleared k w z u / (KoppelmanGram.gram w z : ℂ)^4 := by
  by_cases h : KoppelmanGram.gram w z = 0
  · have hb : lerayRow k w z (star z) = 0 := by
      ext j
      simp [lerayRow, polarizedGram_star, h]
    change numerator _ (lerayRow k w z (star z)) _ = _
    simp [hb, h]
  · exact ordinaryKernel_cancel k w z h u

private theorem cleared_diff (k : Fin 6) {p : V} {W Z : V → Homogeneous}
    {U : V → Fin 3 → Homogeneous} (hw : DifferentiableAt ℝ W p) (hz : DifferentiableAt ℝ Z p)
    (hu : ∀ j, DifferentiableAt ℝ (fun y => U y j) p) (hw0 : W p ≠ 0) :
    DifferentiableAt ℝ (fun y => cleared k (W y) (Z y) (U y)) p := by
  have ha {T : V → Homogeneous} (hT : DifferentiableAt ℝ T p) :
      DifferentiableAt ℝ (fun y => Hefer.Projective.alpha (W y) (T y)) p := by
    simp only [Hefer.Projective.alpha_apply]
    have hden : DifferentiableAt ℝ (fun y => ∑ i, W y i * star (W y i)) p := by fun_prop
    have hnum : DifferentiableAt ℝ (fun y => ∑ i, T y i * star (W y i)) p := by fun_prop
    have hI := ((hasDerivAt_inv (OMA.HolomorphicSurface.projPt_den_ne_zero hw0)).hasFDerivAt.restrictScalars ℝ).comp
      p hden.hasFDerivAt
    simpa only [div_eq_mul_inv, Pi.mul_def, Function.comp_def] using hnum.mul hI.differentiableAt
  have hH (j : Fin 5) : DifferentiableAt ℝ
      (fun y => affineRow k (Hefer.Projective.weightedHefer (W y) (Z y)) j) p := by
    let v := (Pi.single (k.succAbove j) 1 : Homogeneous)
    change DifferentiableAt ℝ (fun y => (Hefer.Projective.alpha (W y) (Z y))^2 *
      Hefer.Projective.heferOne (W y) (Z y) v) p
    simp only [Hefer.Projective.heferOne_apply, Hefer.numerator, Pi.smul_apply, smul_eq_mul]
    have h₁ := ha hz
    have h₂ := ha (differentiableAt_const (c := v))
    fun_prop
  have hN {T : V → Homogeneous} (hT : DifferentiableAt ℝ T p) (j : Fin 5) :
      DifferentiableAt ℝ (fun y => affineNumerator k (W y) (T y) j) p := by
    simp only [affineNumerator_apply, lerayNumerator, dot, Pi.star_apply]
    fun_prop
  let R (y : V) : Matrix (Fin 5) (Fin 5) ℂ :=
    Fin.cons (affineRow k (Hefer.Projective.weightedHefer (W y) (Z y)))
      (Fin.cons (affineNumerator k (W y) (star (Z y) - star (W y)))
        (fun i => affineNumerator k (W y) (U y i)))
  have hR : DifferentiableAt ℝ R p := by
    apply differentiableAt_pi.mpr
    intro i
    apply differentiableAt_pi.mpr
    intro j
    induction i using Fin.cases with
    | zero => exact hH j
    | succ i =>
      induction i using Fin.cases with
      | zero => exact hN (hz.star.sub hw.star) j
      | succ i => exact hN (hu i) j
  have hdet : DifferentiableAt ℝ (Matrix.det : Matrix (Fin 5) (Fin 5) ℂ → ℂ) (R p) :=
    (determinant.toContinuousMultilinearMap.hasStrictFDerivAt (R p)).differentiableAt.restrictScalars ℝ
  exact hdet.comp p hR

private theorem chart_bound (k : Fin 6) {x : V} (W Z : V → Homogeneous)
    {U : V → Fin 3 → Homogeneous} (hw : DifferentiableAt ℝ W x) (hz : DifferentiableAt ℝ Z x)
    (hu : ∀ j, DifferentiableAt ℝ (fun y => U y j) x) (hn : W x ≠ 0) (he : Z x = W x)
    (hG : ∀ y, radiusSq (y-x) ≤ 2 * KoppelmanGram.gram (W y) (Z y)) :
    ∃ C > 0, ∀ᶠ y in 𝓝[≠] x,
      ‖polarizedKernel k (W y) (Z y) (star (Z y)) (U y)‖ ≤ C / ‖y-x‖^7 := by
  have hD := cleared_diff k hw hz hu hn
  obtain ⟨C,hC,hO⟩ := hD.isBigO_sub.exists_pos
  refine ⟨16*C, by positivity, ?_⟩
  filter_upwards [hO.bound.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with y hy hne
  have hpos : 0 < ‖y-x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hlow := (norm_sq_le (y-x)).trans (hG y)
  have hgp : 0 < KoppelmanGram.gram (W y) (Z y) := by nlinarith [sq_pos_of_pos hpos]
  have hpow := pow_le_pow_left₀ (sq_nonneg ‖y-x‖) hlow 4
  have hp : ‖y-x‖^8 ≤ 16*(KoppelmanGram.gram (W y) (Z y))^4 := by
    simpa only [← pow_mul, mul_pow, show (2:ℝ)^4 = 16 by norm_num] using hpow
  change ‖cleared k (W y) (Z y) (U y) - cleared k (W x) (Z x) (U x)‖ ≤ C * ‖y-x‖ at hy
  rw [he, cleared_self, sub_zero] at hy
  rw [ordinaryKernel_cancel k (W y) (Z y) hgp.ne', norm_div, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg hgp.le]
  apply (div_le_div_iff₀ (pow_pos hgp 4) (pow_pos hpos 7)).mpr
  calc _ ≤ (C * ‖y-x‖) * ‖y-x‖^7 := mul_le_mul_of_nonneg_right hy (by positivity)
       _ = C * ‖y-x‖^8 := by ring
       _ ≤ C * (16 * (KoppelmanGram.gram (W y) (Z y))^4) := by gcongr
       _ = _ := by ring

theorem kernel_target_bound (A : ProjectiveChart) {x : V} (hx : x ∈ A.target)
    {u : V → Fin 3 → Homogeneous} (hu : ∀ j, DifferentiableAt ℝ (fun y => u y j) x) :
    ∃ C > 0, ∀ᶠ y in 𝓝[≠] x,
      ‖polarizedKernel A.pivot (A.lift x) (A.lift y) (star (A.lift y)) (u y)‖ ≤ C / ‖y-x‖^7 := by
  have hd := ((A.hol.2.1 x hx).differentiableAt (A.hol.1.mem_nhds hx)).restrictScalars ℝ
  exact chart_bound A.pivot (fun _ => A.lift x) A.lift (differentiableAt_const _) hd hu
    (A.hol.2.2 x hx).1 rfl (KoppelmanGram.chart_lower_bound A x)

theorem kernel_source_bound (A : ProjectiveChart) {x : V} (hx : x ∈ A.target)
    (u : Fin 3 → Homogeneous) :
    ∃ C > 0, ∀ᶠ y in 𝓝[≠] x,
      ‖polarizedKernel A.pivot (A.lift y) (A.lift x) (star (A.lift x)) u‖ ≤ C / ‖y-x‖^7 := by
  have hd := ((A.hol.2.1 x hx).differentiableAt (A.hol.1.mem_nhds hx)).restrictScalars ℝ
  apply chart_bound A.pivot A.lift (fun _ => A.lift x) (U := fun _ => u) hd (differentiableAt_const _)
    (fun _ => differentiableAt_const _) (A.hol.2.2 x hx).1 rfl
  intro y
  have h := KoppelmanGram.chart_lower_bound A y x
  have hrad : radiusSq (x-y) = radiusSq (y-x) := by
    simp only [radiusSq, Pi.sub_apply, norm_sub_rev (x _) (y _)]
  rwa [hrad] at h

/-- The rational coefficient is absolutely integrable in the integration
variable on an actual neighborhood of the diagonal, including its center. -/
theorem kernel_source_integrable (A : ProjectiveChart) {x : V} (hx : x ∈ A.target)
    (u : Fin 3 → Homogeneous) :
    ∃ r > 0, ball x r ⊆ A.target ∧ IntegrableOn
      (fun y => polarizedKernel A.pivot (A.lift y) (A.lift x) (star (A.lift x)) u) (ball x r) := by
  let f (y : V) := polarizedKernel A.pivot (A.lift y) (A.lift x) (star (A.lift x)) u
  obtain ⟨C,hC,hb⟩ := kernel_source_bound A hx u
  have hU : ∀ᶠ y in 𝓝 x, y ∈ A.target := A.hol.1.mem_nhds hx
  have hnear : ∀ᶠ y in 𝓝 x, y ∈ A.target ∧ (y ≠ x → ‖f y‖ ≤ C / ‖y-x‖^7) :=
    hU.and (eventually_nhdsWithin_iff.mp hb)
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp hnear
  have hsub : ball x r ⊆ A.target := fun y hy => (hs hy).1
  refine ⟨r,hr,hsub,?_⟩
  have hm : AEStronglyMeasurable f (volume.restrict (ball x r)) := by
    let g (y : V) := cleared A.pivot (A.lift y) (A.lift x) u
    have hg : ContinuousOn g (ball x r) := by
      intro y hy
      have hD := ((A.hol.2.1 y (hsub hy)).differentiableAt (A.hol.1.mem_nhds (hsub hy))).restrictScalars ℝ
      exact (cleared_diff A.pivot (U := fun _ => u) hD (differentiableAt_const _)
        (fun _ => differentiableAt_const _) (A.hol.2.2 y (hsub hy)).1).continuousAt.continuousWithinAt
    have hG : ContinuousOn (fun y : V => (KoppelmanGram.gram (A.lift y) (A.lift x) : ℂ)^4) (ball x r) := by
      have hL : ContinuousOn A.lift (ball x r) := (A.hol.2.1.continuousOn).mono hsub
      unfold KoppelmanGram.gram KoppelmanGram.minor
      fun_prop
    have he : f = fun y => g y / (KoppelmanGram.gram (A.lift y) (A.lift x) : ℂ)^4 :=
      funext fun y => ordinary_eq_cleared _ _ _ _
    rw [he]
    exact ((hg.aestronglyMeasurable measurableSet_ball).aemeasurable.div
      (hG.aestronglyMeasurable measurableSet_ball).aemeasurable).aestronglyMeasurable
  let major (v : V) : ℝ := C * ‖v‖ ^ (-(7:ℝ))
  have hmajor : IntegrableOn major (ball 0 r) := by
    apply integrableOn_ball_of_norm_le_rpow (μ := volume) (C := C) (α := 7)
      (by rw [Martinelli.real_dimension]; decide) (by rw [Martinelli.real_dimension]; norm_num)
    · exact .of_forall fun v => Real.norm_of_nonneg (mul_nonneg hC.le (Real.rpow_nonneg (norm_nonneg _) _)) |>.le
    · exact (show Measurable major by dsimp [major]; fun_prop).aestronglyMeasurable
  have hi := (hmajor.integrable_indicator measurableSet_ball).comp_sub_right x
  have hi' : Integrable (fun y : V => (ball (0:V) r).indicator major (y-x)) (volume.restrict (ball x r)) :=
    hi.integrableOn
  apply hi'.mono' hm
  filter_upwards [ae_restrict_mem measurableSet_ball,
    ae_restrict_of_ae (μ := volume) (volume.ae_ne x)] with y hy hne
  have hy0 : y-x ∈ ball 0 r := by simpa [mem_ball, dist_eq_norm] using hy
  rw [indicator_of_mem hy0]
  simpa [major, Real.rpow_neg (norm_nonneg _), Real.rpow_ofNat, div_eq_mul_inv] using (hs hy).2 hne

end
end OMA.FermatFourfold.Pham.KoppelmanOff
