import PhaseLinking.GaussianCoordinates

/-! The joint law of two complex projections of an isotropic Gaussian depends
only on the Hermitian Gram matrix of the two directions. -/

namespace PhaseLinking

open MeasureTheory ProbabilityTheory
open scoped ComplexConjugate
noncomputable section

abbrev SampleRow (m : ℕ) := EuclideanSpace ℂ (Fin m)

private def projectPair {m : ℕ} (x y z : SampleRow m) : SampleRow 2 :=
  WithLp.toLp 2 ![inner ℂ x z, inner ℂ y z]

private theorem projectPair_measurable {m : ℕ} (x y : SampleRow m) :
    Measurable (projectPair x y) := by
  apply (MeasurableEquiv.toLp 2 _).measurable.comp
  apply measurable_pi_lambda
  intro i
  fin_cases i <;> change Measurable (fun z : SampleRow m => inner ℂ _ z) <;> fun_prop

private theorem re_row_inner {m : ℕ} (u v : SampleRow m) :
    inner ℝ u v = (inner ℂ u v).re := by
  simp only [PiLp.inner_apply, Complex.re_sum]
  rfl

private theorem projection_inner {m : ℕ} (x y z : SampleRow m) (t : SampleRow 2) :
    inner ℝ (projectPair x y z) t = inner ℝ z (t 0 • x + t 1 • y) := by
  rw [re_row_inner, re_row_inner]
  apply congrArg Complex.re
  rw [PiLp.inner_apply, Fin.sum_univ_two, inner_add_right, inner_smul_right, inner_smul_right]
  simp [projectPair, inner_conj_symm]

private theorem charFun_projectPair {m : ℕ} (x y : SampleRow m) (t : SampleRow 2) :
    charFun ((stdGaussian (SampleRow m)).map (projectPair x y)) t =
      Complex.exp (- (‖t 0 • x + t 1 • y‖ : ℂ) ^ 2 / 2) := by
  rw [charFun_apply, integral_map (projectPair_measurable x y).aemeasurable (by fun_prop)]
  simp_rw [projection_inner, ← charFun_apply, charFun_stdGaussian]

private theorem projected_law_congr {m k : ℕ} (x y : SampleRow m) (p q : SampleRow k)
    (hx : ‖x‖ = ‖p‖) (hy : ‖y‖ = ‖q‖) (hxy : inner ℂ x y = inner ℂ p q) :
    (stdGaussian _).map (projectPair x y) = (stdGaussian _).map (projectPair p q) := by
  let := Measure.isProbabilityMeasure_map (μ := stdGaussian _) (projectPair_measurable x y).aemeasurable
  let := Measure.isProbabilityMeasure_map (μ := stdGaussian _) (projectPair_measurable p q).aemeasurable
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_projectPair, charFun_projectPair]
  have heq : ‖t 0 • x + t 1 • y‖ ^ 2 = ‖t 0 • p + t 1 • q‖ ^ 2 := by
    simp only [@norm_add_sq ℂ, norm_smul, inner_smul_left, inner_smul_right, hx, hy, hxy]
  rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, heq]

/-- Two pairs of directions with the same Gram matrix have the same joint
Gaussian projection law, even in different ambient dimensions. -/
theorem gaussian_projection_pair_law {m k : ℕ} (x y : SampleRow m) (p q : SampleRow k)
    (hx : ‖x‖ = ‖p‖) (hy : ‖y‖ = ‖q‖) (hxy : inner ℂ x y = inner ℂ p q) :
    (stdGaussian (SampleRow m)).map (fun z => (inner ℂ x z, inner ℂ y z)) =
      (stdGaussian (SampleRow k)).map (fun z => (inner ℂ p z, inner ℂ q z)) := by
  have h := projected_law_congr x y p q hx hy hxy
  have hm : Measurable (fun z : SampleRow 2 => (z 0, z 1)) := by fun_prop
  have hh := congrArg (Measure.map (fun z : SampleRow 2 => (z 0, z 1))) h
  rw [Measure.map_map hm (projectPair_measurable _ _), Measure.map_map hm (projectPair_measurable _ _)] at hh
  exact hh

private def firstMix (a b : ℝ) : SampleRow 3 := WithLp.toLp 2 ![(a:ℂ), (b:ℂ), 0]
private def secondMix (a b : ℝ) : SampleRow 3 := WithLp.toLp 2 ![(a:ℂ), 0, (b:ℂ)]

private theorem triple_coordinates :
    MeasurePreserving (fun z : SampleRow 3 => (z 0, z 1, z 2))
      (stdGaussian _) ((stdGaussian ℂ).prod ((stdGaussian ℂ).prod (stdGaussian ℂ))) := by
  have h : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 3 → ℂ))
      (Measure.pi fun _ => stdGaussian ℂ) (stdGaussian _) :=
    ⟨(MeasurableEquiv.toLp 2 _).measurable, stdComplexVec_eq_product⟩
  exact ((((MeasurePreserving.id (stdGaussian ℂ)).prod (measurePreserving_finTwoArrow (stdGaussian ℂ))).comp
    (measurePreserving_piFinSuccAbove (fun _ : Fin 3 => stdGaussian ℂ) 0)).comp
      (h.symm _))

/-- The two projections have a representation with one common independent
Gaussian coordinate and one independent residual coordinate per projection. -/
theorem gaussian_pair_mixture {m : ℕ} (x y : SampleRow m) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    {a b : ℝ} (hab : a^2+b^2=1) (hxy : inner ℂ x y = ((a ^ 2 : ℝ) : ℂ)) :
    (stdGaussian (SampleRow m)).map (fun z => (inner ℂ x z, inner ℂ y z)) =
      ((stdGaussian ℂ).prod ((stdGaussian ℂ).prod (stdGaussian ℂ))).map
        (fun v => ((a:ℂ)*v.1 + (b:ℂ)*v.2.1, (a:ℂ)*v.1 + (b:ℂ)*v.2.2)) := by
  have hp : ‖firstMix a b‖ ^ 2 = 1 := by
    simpa [EuclideanSpace.norm_sq_eq, firstMix, Fin.sum_univ_three, Complex.norm_real, sq_abs] using hab
  have hq : ‖secondMix a b‖ ^ 2 = 1 := by
    simpa [EuclideanSpace.norm_sq_eq, secondMix, Fin.sum_univ_three, Complex.norm_real, sq_abs] using hab
  have hpq : inner ℂ (firstMix a b) (secondMix a b) = ((a^2 : ℝ) : ℂ) := by
    simp [PiLp.inner_apply, firstMix, secondMix, Fin.sum_univ_three, pow_two]
  have h := gaussian_projection_pair_law x y (firstMix a b) (secondMix a b)
    (by rw [hx]; nlinarith [norm_nonneg (firstMix a b)])
    (by rw [hy]; nlinarith [norm_nonneg (secondMix a b)]) (hxy.trans hpq.symm)
  rw [← triple_coordinates.map_eq, Measure.map_map (by fun_prop) triple_coordinates.measurable]
  apply h.trans
  congr 1
  funext z
  simp [PiLp.inner_apply, Fin.sum_univ_three, firstMix, secondMix, mul_comm]

private theorem scalar_ae_ne_zero : ∀ᵐ z ∂stdGaussian ℂ, z ≠ 0 := by
  have hp : MeasurePreserving (fun z : ℂ => ‖z‖^2 / 2) (stdGaussian ℂ) (expMeasure 1) :=
    ⟨by fun_prop, half_sq_norm_stdGaussian⟩
  have h : ∀ᵐ z ∂stdGaussian ℂ, 0 < ‖z‖^2 / 2 :=
    hp.quasiMeasurePreserving.tendsto_ae exp_one_ae_pos
  filter_upwards [h] with z hz
  rintro rfl
  simp at hz

theorem inner_row_ae_ne_zero {m : ℕ} {x : SampleRow m} (hx : x ≠ 0) :
    ∀ᵐ z ∂stdGaussian (SampleRow m), inner ℂ x z ≠ 0 := by
  let u := (‖x‖ : ℂ)⁻¹ • x
  have hu : ‖u‖ = 1 := by simp [u, norm_smul, hx]
  have huu : inner ℂ u u = ((1^2 : ℝ) : ℂ) := by simp [inner_self_eq_norm_sq_to_K, hu]
  have hl := gaussian_pair_mixture u u hu hu (b := 0) (by norm_num) huu
  let μ := stdGaussian ℂ
  have hf : Measurable (fun p : ℂ × ℂ => p.1) := measurable_fst
  have hg : MeasurePreserving (fun z : SampleRow m => inner ℂ u z) (stdGaussian _) μ := by
    refine ⟨by fun_prop, ?_⟩
    have hh := congrArg (Measure.map (fun p : ℂ × ℂ => p.1)) hl
    rw [Measure.map_map hf (by fun_prop), Measure.map_map hf (by fun_prop)] at hh
    simpa [Function.comp_def, measurePreserving_fst.map_eq, μ] using hh
  have h : ∀ᵐ z ∂stdGaussian (SampleRow m), inner ℂ u z ≠ 0 :=
    hg.quasiMeasurePreserving.tendsto_ae scalar_ae_ne_zero
  filter_upwards [h] with z hz
  intro he
  exact hz (by simp [u, he])

theorem gaussian_row_ae_ne_zero (n : ℕ) :
    ∀ᵐ x ∂stdGaussian (SampleRow (n+1)), x ≠ 0 := by
  let u : SampleRow (n+1) := EuclideanSpace.single 0 1
  have hu : u ≠ 0 := by simp [u]
  filter_upwards [inner_row_ae_ne_zero hu] with x hx
  intro he
  exact hx (by simp [he])

end
end PhaseLinking
