import PhaseLinking.Star
import PhaseLinking.RowTriangle
import PhaseLinking.RawSamples
import PhaseLinking.OverlapMean
import PhaseLinking.GaussianTriangle

/-! Transport of a conditional closure-cosine estimate to the raw observation model. -/

namespace PhaseLinking

open MeasureTheory ProbabilityTheory
open scoped ComplexConjugate
noncomputable section

private abbrev Row (m : ℕ) := EuclideanSpace ℂ (Fin m)

theorem raw_rowTriangleCos {m : ℕ} (s : Observations 3 m) :
    rowTriangleCos (standardizedSampleRow s 0) (standardizedSampleRow s 1)
      (standardizedSampleRow s 2) = triangleCosine s 0 1 2 := by
  have harg (a : ℂ) : ((2 : ℂ) * a).arg = a.arg := Complex.arg_real_mul a (by norm_num : 0 < (2 : ℝ))
  unfold rowTriangleCos triangleCosine
  simp only [inner_standardizedSampleRow, harg]
  have ha :
      (((gram s 1 0).arg + (gram s 2 1).arg + (gram s 0 2).arg : ℝ) : Real.Angle) =
      -(((gram s 0 1).arg + (gram s 1 2).arg + (gram s 2 0).arg : ℝ) : Real.Angle) := by
    simp only [Real.Angle.coe_add, gram_reverse s 0 1, gram_reverse s 1 2,
      gram_reverse s 2 0, Complex.arg_conj_coe_angle]
    abel
  simpa only [Real.Angle.cos_coe, Real.Angle.cos_neg] using congrArg Real.Angle.cos ha

private theorem measurable_row_cos {m : ℕ} :
    Measurable (fun p : Row m × Row m × Row m => rowTriangleCos p.1 p.2.1 p.2.2) := by
  unfold rowTriangleCos
  fun_prop

private theorem row_cos_integrable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {m : ℕ} {a b c : X → Row m} (ha : Measurable a)
    (hb : Measurable b) (hc : Measurable c) :
    Integrable (fun x => rowTriangleCos (a x) (b x) (c x)) μ := by
  have hm := measurable_row_cos.comp (ha.prodMk (hb.prodMk hc))
  apply (integrable_const (μ := μ) (1 : ℝ)).mono' hm.aestronglyMeasurable
  exact ae_of_all _ fun x => abs_le.mpr ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩

theorem triangleMean_eq_gaussian_rows (m : ℕ) :
    triangleMean m = ∫ p : Row m × Row m × Row m, rowTriangleCos p.1 p.2.1 p.2.2
      ∂(stdGaussian (Row m)).prod ((stdGaussian (Row m)).prod (stdGaussian (Row m))) := by
  let hp := rawThreeRows_preserves m
  rw [← hp.map_eq, integral_map hp.measurable.aemeasurable measurable_row_cos.aestronglyMeasurable]
  exact integral_congr_ae (ae_of_all _ fun z => (raw_rowTriangleCos z).symm)

theorem normalized_inner_integrable {m : ℕ} (x : Row m) :
    Integrable (fun y => ‖inner ℂ x y‖ / (‖x‖ * ‖y‖)) (stdGaussian (Row m)) := by
  have hm : Measurable (fun y : Row m => ‖inner ℂ x y‖ / (‖x‖ * ‖y‖)) := by fun_prop
  apply (integrable_const (μ := stdGaussian (Row m)) (1 : ℝ)).mono' hm.aestronglyMeasurable
  refine ae_of_all _ fun y => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  by_cases hz : ‖x‖ * ‖y‖ = 0
  · simp [hz]
  · exact (div_le_one (lt_of_le_of_ne (by positivity) (Ne.symm hz))).mpr (norm_inner_le_norm x y)

private theorem triangleMean_ge_of_slices (m : ℕ) (a : ℝ)
    (hnz : ∀ᵐ x ∂stdGaussian (Row m), x ≠ 0)
    (hp : ∀ {x : Row m}, x ≠ 0 → ∀ᵐ y ∂stdGaussian (Row m), inner ℂ x y ≠ 0)
    (hmean : ∀ {x : Row m}, x ≠ 0 →
      ∫ y, ‖inner ℂ x y‖ / (‖x‖ * ‖y‖) ∂stdGaussian (Row m) = a)
    (hcond : ∀ x y : Row m, inner ℂ x y ≠ 0 →
      Real.pi / 4 * (‖inner ℂ x y‖ / (‖x‖ * ‖y‖)) ≤
        ∫ z, rowTriangleCos x y z ∂stdGaussian (Row m)) :
    Real.pi / 4 * a ≤ triangleMean m := by
  let μ := stdGaussian (Row m)
  let f := fun p : Row m × Row m × Row m => rowTriangleCos p.1 p.2.1 p.2.2
  have hf : Integrable f (μ.prod (μ.prod μ)) := row_cos_integrable
    measurable_fst (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd)
  rw [triangleMean_eq_gaussian_rows, integral_prod f hf]
  calc
    _ = ∫ _ : Row m, Real.pi / 4 * a ∂μ := by simp [μ]
    _ ≤ _ := by
      apply integral_mono_ae (integrable_const _) hf.integral_prod_left
      filter_upwards [hnz] with x hx
      have hxy : Integrable (fun p : Row m × Row m => rowTriangleCos x p.1 p.2) (μ.prod μ) :=
        row_cos_integrable measurable_const measurable_fst measurable_snd
      change _ ≤ ∫ p : Row m × Row m, rowTriangleCos x p.1 p.2 ∂μ.prod μ
      rw [← hmean hx, ← integral_const_mul, integral_prod _ hxy]
      apply integral_mono_ae ((normalized_inner_integrable x).const_mul _) hxy.integral_prod_left
      exact (hp hx).mono fun y hy => hcond x y hy

/-- A raw Gaussian triangle contributes at least π/4 times the mean overlap
of two independent directions in the complex sample space. -/
theorem triangleMean_ge_overlap (n : ℕ) :
    Real.pi / 4 * overlapMean n ≤ triangleMean (n+1) :=
  triangleMean_ge_of_slices (n+1) (overlapMean n) (gaussian_row_ae_ne_zero n)
    inner_row_ae_ne_zero (expected_normalized_overlap n) conditional_triangle_phase_lower

end
end PhaseLinking
