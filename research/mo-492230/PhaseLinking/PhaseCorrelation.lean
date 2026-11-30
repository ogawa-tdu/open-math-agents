import PhaseLinking.PhaseUnit
import PhaseLinking.PlanarGaussianMoments
import PhaseLinking.PlanarGaussianRotation

/-! A lower bound on the phase correlation of two complex Gaussian linear combinations
with one common component. -/

namespace PhaseLinking

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace
noncomputable section

private abbrev γ := stdGaussian ℂ

private def ph (a b : ℝ) (g x : ℂ) := phaseUnit ((a:ℂ)*g+(b:ℂ)*x)
private def phMean (a b : ℝ) (g : ℂ) := ∫ x, ph a b g x ∂γ

private theorem ph_bound (a b : ℝ) (g x : ℂ) : ‖ph a b g x‖ ≤ 1 :=
  norm_phaseUnit_le _

private theorem ph_integrable (a b : ℝ) (g : ℂ) : Integrable (ph a b g) γ :=
  (integrable_const (1 : ℝ)).mono' (Measurable.aestronglyMeasurable (by unfold ph; fun_prop))
    (ae_of_all _ (ph_bound a b g))

private theorem mean_bound (a b : ℝ) (g : ℂ) : ‖phMean a b g‖ ≤ 1 := by
  simpa [phMean] using norm_integral_le_of_norm_le_const (μ := γ) (ae_of_all _ (ph_bound a b g))

private theorem mean_measurable (a b : ℝ) : Measurable (phMean a b) := by
  have h : StronglyMeasurable (fun p : ℂ × ℂ => ph a b p.1 p.2) := by unfold ph; fun_prop
  exact h.integral_prod_right'.measurable

private theorem real_inner_eq_phaseProduct (u v : ℂ) :
    ⟪phaseUnit u, phaseUnit v⟫_ℝ = phaseProduct u v := by
  rw [real_inner_eq_re_inner ℂ, RCLike.inner_apply, mul_comm]
  rfl

private theorem inner_gaussian_phase (z : ℂ) : ⟪z, phaseUnit z⟫_ℝ = ‖z‖ := by
  rw [real_inner_eq_re_inner ℂ, RCLike.inner_apply, mul_comm]
  exact conj_mul_phaseUnit_re z

private theorem common_component_identity (a b : ℝ) :
    (∫ p : ℂ × ℂ × ℂ, phaseProduct ((a:ℂ)*p.1 + (b:ℂ)*p.2.1)
      ((a:ℂ)*p.1 + (b:ℂ)*p.2.2) ∂γ.prod (γ.prod γ)) =
      ∫ g, ‖phMean a b g‖^2 ∂γ := by
  have hbound {X : Type} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
      (u v : X → ℂ) (hu : Measurable u) (hv : Measurable v) :
      Integrable (fun p => phaseProduct (u p) (v p)) μ := by
    apply (integrable_const (1:ℝ)).mono'
    · exact (measurable_phaseProduct.comp (hu.prodMk hv)).aestronglyMeasurable
    · exact ae_of_all _ fun p => abs_phaseProduct_le _ _
  rw [integral_prod _ (hbound _ _ _ (by fun_prop) (by fun_prop))]
  apply integral_congr_ae
  filter_upwards with g
  rw [integral_prod _ (hbound _ _ _ (by fun_prop) (by fun_prop))]
  simp only [← real_inner_eq_phaseProduct]
  change (∫ x, ∫ y, ⟪ph a b g x, ph a b g y⟫_ℝ ∂γ ∂γ) = ‖phMean a b g‖^2
  simp_rw [integral_inner (ph_integrable a b g)]
  change (∫ x, ⟪ph a b g x, phMean a b g⟫_ℝ ∂γ) = _
  simp_rw [real_inner_comm (phMean a b g) (ph a b g _)]
  rw [integral_inner (ph_integrable a b g)]
  exact real_inner_self_eq_norm_sq _

private theorem mean_projection {a b : ℝ} (hab : a^2 + b^2 = 1) :
    (∫ g, ⟪g, phMean a b g⟫_ℝ ∂γ) = a * (∫ g : ℂ, ‖g‖ ∂γ) := by
  let rot := fun p : ℂ × ℂ => ((a:ℂ)*p.1+(b:ℂ)*p.2, (b:ℂ)*p.1-(a:ℂ)*p.2)
  let F := fun p : ℂ × ℂ => ⟪a • p.1 + b • p.2, phaseUnit p.1⟫_ℝ
  have hF : Measurable F := by dsimp [F]; fun_prop
  have hrot : Measurable rot := by dsimp [rot]; fun_prop
  have hpair : (γ.prod γ).map rot = γ.prod γ := planar_gaussian_pair_mixing hab
  have hinv : (∫ p, F (rot p) ∂γ.prod γ) = ∫ p, F p ∂γ.prod γ := by
    rw [← integral_map hrot.aemeasurable hF.aestronglyMeasurable, hpair]
  have hc : (a:ℂ)^2+(b:ℂ)^2=1 := by exact_mod_cast hab
  have hcomp (p : ℂ × ℂ) : F (rot p) = ⟪p.1, ph a b p.1 p.2⟫_ℝ := by
    have hz : a • ((a:ℂ)*p.1+(b:ℂ)*p.2) + b • ((b:ℂ)*p.1-(a:ℂ)*p.2) = p.1 := by
      simp only [Complex.real_smul]
      linear_combination p.1 * hc
    simp only [F, rot, ph, hz]
  simp_rw [hcomp] at hinv
  have hnr : Integrable (fun z : ℂ => ‖z‖) γ := IsGaussian.integrable_fun_id.norm
  have hL : Integrable (fun p : ℂ × ℂ => ⟪p.1, ph a b p.1 p.2⟫_ℝ) (γ.prod γ) := by
    apply (hnr.comp_fst γ).mono'
    · unfold ph; fun_prop
    · filter_upwards with p
      exact (norm_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (ph_bound ..))
  have hR : Integrable F (γ.prod γ) := by
    apply (((hnr.comp_fst γ).const_mul ‖a‖).add ((hnr.comp_snd γ).const_mul ‖b‖)).mono'
      hF.aestronglyMeasurable
    filter_upwards with p
    refine (norm_inner_le_norm _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
      (norm_phaseUnit_le _)).trans ?_)
    change _ ≤ ‖a‖ * ‖p.1‖ + ‖b‖ * ‖p.2‖
    simpa only [norm_smul] using norm_add_le (a • p.1) (b • p.2)
  rw [integral_prod _ hL, integral_prod _ hR] at hinv
  simp_rw [integral_inner (ph_integrable a b _)] at hinv
  change (∫ g, ⟪g, phMean a b g⟫_ℝ ∂γ) = _ at hinv
  rw [hinv, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  simp only [F, inner_add_left, real_inner_smul_left, inner_gaussian_phase]
  have hInt : Integrable (fun y : ℂ => ⟪y, phaseUnit x⟫_ℝ) γ := by
    apply hnr.mono' (by fun_prop)
    exact ae_of_all _ fun y => (norm_inner_le_norm _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) (norm_phaseUnit_le _))
  rw [integral_add (integrable_const _) (hInt.const_mul _), integral_const_mul]
  simp_rw [real_inner_comm (phaseUnit x) _]
  rw [integral_const_mul b, integral_inner IsGaussian.integrable_fun_id, integral_id_stdGaussian]
  simp

/-- Two Gaussian phasors sharing a component of covariance `a²` have mean cosine
similarity at least `π a² / 4`. -/
theorem phaseProduct_shared_lower {a b : ℝ} (_ha : 0 ≤ a) (_hb : 0 ≤ b) (hab : a^2+b^2=1) :
    Real.pi / 4 * a^2 ≤ ∫ p : ℂ × ℂ × ℂ,
      phaseProduct ((a:ℂ)*p.1 + (b:ℂ)*p.2.1) ((a:ℂ)*p.1 + (b:ℂ)*p.2.2)
      ∂(stdGaussian ℂ).prod ((stdGaussian ℂ).prod (stdGaussian ℂ)) := by
  rw [common_component_identity]
  let k := a * (Real.sqrt 2 * Real.sqrt Real.pi / 2) / 2
  have hcross := mean_projection hab
  rw [planar_gaussian_mean_radius] at hcross
  have hM : Integrable (fun g => ‖phMean a b g‖^2) γ := by
    apply (integrable_const (1:ℝ)).mono' (((mean_measurable a b).norm.pow_const 2).aestronglyMeasurable)
    filter_upwards with g
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [mean_bound a b g, norm_nonneg (phMean a b g)]
  have hC : Integrable (fun g => ⟪g, phMean a b g⟫_ℝ) γ := by
    apply IsGaussian.integrable_fun_id.norm.mono'
    · have hm := mean_measurable a b; fun_prop
    · exact ae_of_all _ fun g => (norm_inner_le_norm _ _).trans
        (mul_le_of_le_one_right (norm_nonneg _) (mean_bound a b g))
  have hG : Integrable (fun z : ℂ => ‖z‖^2) γ := IsGaussian.memLp_two_id.norm.integrable_sq
  have hp (g : ℂ) :
      2*k*⟪g, phMean a b g⟫_ℝ - k^2*‖g‖^2 ≤ ‖phMean a b g‖^2 := by
    have hs := norm_sub_sq_real (k • g) (phMean a b g)
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_left] at hs
    nlinarith [sq_nonneg ‖k • g - phMean a b g‖]
  have h := integral_mono ((hC.const_mul (2*k)).sub (hG.const_mul (k^2))) hM hp
  simp only [Pi.sub_apply] at h
  rw [integral_sub (hC.const_mul (2*k)) (hG.const_mul (k^2)), integral_const_mul,
    integral_const_mul, hcross, planar_gaussian_mean_sq_radius] at h
  dsimp [k] at h
  ring_nf at h
  rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt Real.pi_pos.le] at h
  linarith

end
end PhaseLinking
