import HPLMass

/-! Directional integration by parts on real finite-dimensional vector spaces,
including complex-valued weights supported only near the test function. -/
noncomputable section
namespace OMA.HodgeLelong
open MeasureTheory Filter Set Metric Complex
open scoped Topology ContDiff


variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

def directional (u : V) (f : V → ℂ) (x : V) : ℂ := fderiv ℝ f x u

theorem directional_smooth {f : V → ℂ} (hf : ContDiff ℝ ∞ f) (u : V) :
    ContDiff ℝ ∞ (directional u f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem directional_support (u : V) (f : V → ℂ) : tsupport (directional u f) ⊆ tsupport f :=
  tsupport_fderiv_apply_subset ℝ u

theorem directional_compact {f : V → ℂ} (hc : HasCompactSupport f) (u : V) :
    HasCompactSupport (directional u f) := hc.fderiv_apply ℝ u

variable [FiniteDimensional ℝ V] [MeasureSpace V] [BorelSpace V]
  [Measure.IsAddHaarMeasure (volume : Measure V)] {g f : V → ℂ}

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
theorem directional_integrable (hf : Continuous f) (hc : HasCompactSupport f)
    (hg : ∀ x ∈ tsupport f, ContinuousAt g x) :
    Integrable (fun x => g x * f x) := by
  refine Continuous.integrable_of_hasCompactSupport ?_ hc.mul_left
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x ∈ tsupport f
  · exact (hg x hx).mul hf.continuousAt
  · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
    simp [hy]

theorem directional_ibp (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hg : ∀ x ∈ tsupport f, ContDiffAt ℝ 1 g x) (u : V) :
    (∫ x, g x * directional u f x) = -(∫ x, directional u g x * f x) := by
  refine integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (f := g) (g := f) (v := u)
    (directional_integrable hf.continuous hc ?_)
    (directional_integrable (directional_smooth hf u).continuous (directional_compact hc u) ?_)
    (directional_integrable hf.continuous hc fun x hx => (hg x hx).continuousAt)
    (fun x hx => (hg x hx).differentiableAt (by simp))
    (fun x _ => hf.differentiable (by simp) x)
  · intro x hx
    exact (((hg x hx).fderiv_right (m := 0) (by norm_num)).clm_apply
      contDiffAt_const).continuousAt
  · exact fun x hx => (hg x (directional_support u f hx)).continuousAt

theorem directional_integral_zero (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (u : V) :
    (∫ x, directional u f x) = 0 := by
  simpa [directional] using directional_ibp (g := fun _ => 1) hf hc (fun _ _ => contDiffAt_const) u

theorem directional_ibp_twice (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hg : ∀ x ∈ tsupport f, ContDiffAt ℝ 2 g x) (u v : V) :
    Integrable (fun x => g x * directional u (directional v f) x) ∧
    Integrable (fun x => directional v (directional u g) x * f x) ∧
    (∫ x, g x * directional u (directional v f) x) =
      ∫ x, directional v (directional u g) x * f x := by
  have hgu (x) (hx : x ∈ tsupport f) : ContDiffAt ℝ 1 (directional u g) x :=
    ((hg x hx).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  refine ⟨directional_integrable (directional_smooth (directional_smooth hf v) u).continuous
      (directional_compact (directional_compact hc v) u) (fun x hx =>
        (hg x (directional_support v f (directional_support u _ hx))).continuousAt),
    directional_integrable hf.continuous hc (fun x hx =>
      (((hgu x hx).fderiv_right (m := 0) (by norm_num)).clm_apply contDiffAt_const).continuousAt),?_⟩
  rw [directional_ibp (directional_smooth hf v) (directional_compact hc v)
      (fun x hx => (hg x (directional_support v f hx)).of_le (by norm_num)),
    directional_ibp hf hc hgu,neg_neg]


end OMA.HodgeLelong
