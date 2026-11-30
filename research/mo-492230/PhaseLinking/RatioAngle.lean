import PhaseLinking.ProjectedPair

/-! The principal argument of a ratio of independent circular Gaussians is uniform. -/

namespace PhaseLinking

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section

private abbrev γ := stdGaussian ℂ
private abbrev Γ := γ.prod γ
private abbrev A := AddCircle (2 * Real.pi)

private instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

private def ratioPhase (p : ℂ × ℂ) : A := ((p.2 / p.1).arg : A)

private theorem measurable_ratioPhase : Measurable ratioPhase :=
  AddCircle.measurable_mk'.comp (Complex.measurable_arg.comp (measurable_snd.div measurable_fst))

private theorem ratio_ae_ne_zero : ∀ᵐ p ∂Γ, p.2 / p.1 ≠ 0 := by
  have h₁ : ∀ᵐ p ∂Γ, p.1 ≠ 0 := Measure.quasiMeasurePreserving_fst.tendsto_ae scalar_ae_ne_zero
  have h₂ : ∀ᵐ p ∂Γ, p.2 ≠ 0 := Measure.quasiMeasurePreserving_snd.tendsto_ae scalar_ae_ne_zero
  filter_upwards [h₁, h₂] with p hp hq
  exact div_ne_zero hq hp

private theorem circular_ratio_phase_law :
    Γ.map ratioPhase = (ENNReal.ofReal (2 * Real.pi))⁻¹ • (volume : Measure A) := by
  let ν := Γ.map ratioPhase
  let : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map measurable_ratioPhase.aemeasurable
  let : ν.IsAddLeftInvariant := by
    constructor
    intro a
    let c : Circle := (show Real.Angle from a).toCircle
    have hc : ((c : ℂ).arg : A) = a := Real.Angle.arg_toCircle _
    let rot := rotation c
    have hp : MeasurePreserving rot γ γ := ⟨rot.continuous.measurable, stdGaussian_map rot⟩
    have hrot := (MeasurePreserving.id γ).prod hp
    change (Γ.map ratioPhase).map (a + ·) = Γ.map ratioPhase
    rw [Measure.map_map (by fun_prop) measurable_ratioPhase]
    calc
      _ = Γ.map (ratioPhase ∘ Prod.map id rot) := Measure.map_congr (by
        filter_upwards [ratio_ae_ne_zero] with p hn
        change a + ((p.2 / p.1).arg : A) = (((c : ℂ) * p.2 / p.1).arg : A)
        rw [mul_div_assoc, ← hc]
        exact (Complex.arg_mul_coe_angle (Circle.coe_ne_zero _) hn).symm)
      _ = _ := by rw [← Measure.map_map measurable_ratioPhase hrot.measurable, hrot.map_eq]
  have h := Measure.isAddInvariant_eq_smul_of_compactSpace ν (volume : Measure A)
  let c := Measure.addHaarScalarFactor ν (volume : Measure A)
  change ν = c • volume at h
  have he := congrArg (fun μ : Measure A => μ univ) h
  change ν univ = (c • (volume : Measure A)) univ at he
  simp only [measure_univ, Measure.smul_apply, AddCircle.measure_univ, ENNReal.smul_def,
    smul_eq_mul] at he
  have hc : (c : ℝ≥0∞) = (ENNReal.ofReal (2 * Real.pi))⁻¹ := by
    calc
      _ = (c : ℝ≥0∞) * ENNReal.ofReal (2 * Real.pi) * (ENNReal.ofReal (2 * Real.pi))⁻¹ := by
        rw [mul_assoc, ENNReal.mul_inv_cancel (by positivity) ENNReal.ofReal_ne_top, mul_one]
      _ = _ := by rw [← he, one_mul]
  rw [← hc]
  exact h

/-- The Gaussian ratio has a uniform principal argument on (-π,π]. -/
theorem gaussian_ratio_arg_law :
    Γ.map (fun p => (p.2 / p.1).arg) = (ENNReal.ofReal (2 * Real.pi))⁻¹ •
      volume.restrict (Ioc (-Real.pi) Real.pi) := by
  let I := Ioc (-Real.pi) (-Real.pi + 2 * Real.pi)
  let rep : A → ℝ := fun a => ((AddCircle.measurableEquivIoc (2 * Real.pi) (-Real.pi) a) : ℝ)
  have hm : Measurable rep :=
    measurable_subtype_coe.comp (AddCircle.measurableEquivIoc _ _).measurable
  have he (x : ℝ) (hx : x ∈ I) : rep (x : A) = x := by
    exact congrArg Subtype.val (AddCircle.equivIoc_coe_eq hx)
  have hrep (p : ℂ × ℂ) : rep (ratioPhase p) = (p.2 / p.1).arg := by
    apply he
    simpa [I, show -Real.pi + 2 * Real.pi = Real.pi by ring] using Complex.arg_mem_Ioc (p.2/p.1)
  have hv : (volume : Measure A).map rep = volume.restrict I := by
    have hg := AddCircle.measurePreserving_mk (2 * Real.pi) (-Real.pi)
    rw [← hg.map_eq, Measure.map_map hm hg.measurable]
    calc
      _ = (volume.restrict I).map id := Measure.map_congr
        ((ae_restrict_mem (μ := volume) (show MeasurableSet I from measurableSet_Ioc)).mono he)
      _ = _ := Measure.map_id
  rw [← show rep ∘ ratioPhase = (fun p : ℂ × ℂ => (p.2/p.1).arg) from funext hrep,
    ← Measure.map_map hm measurable_ratioPhase, circular_ratio_phase_law, Measure.map_smul, hv]
  simp [I, show -Real.pi + 2*Real.pi = Real.pi by ring]

private theorem ratio_ae_arg_ne (c : ℝ) : ∀ᵐ p ∂Γ, (p.2/p.1).arg ≠ c := by
  let f := fun p : ℂ × ℂ => (p.2/p.1).arg
  have hm : Measurable f := Complex.measurable_arg.comp (measurable_snd.div measurable_fst)
  have hz : Γ.map f {c} = 0 := by
    rw [show Γ.map f = _ from gaussian_ratio_arg_law, Measure.smul_apply]
    simp
  rw [Measure.map_apply hm (measurableSet_singleton c)] at hz
  apply ae_iff.mpr
  simpa only [preimage, mem_singleton_iff, not_not] using hz

theorem gaussian_ratio_ae_im_ne_zero : ∀ᵐ p ∂Γ, (p.2/p.1).im ≠ 0 := by
  filter_upwards [ratio_ae_arg_ne 0, ratio_ae_arg_ne Real.pi] with p h0 hπ
  intro hi
  by_cases hr : 0 ≤ (p.2 / p.1).re
  · exact h0 (Complex.arg_eq_zero_iff.mpr ⟨hr, hi⟩)
  · exact hπ (Complex.arg_eq_pi_iff.mpr ⟨lt_of_not_ge hr, hi⟩)

theorem gaussian_ratio_score_integral :
    ∫ p : ℂ × ℂ, 3 * Real.cos ((p.2 / p.1).arg / 3) ∂Γ = 9 * Real.sqrt 3 / (2 * Real.pi) := by
  let φ := fun t : ℝ => 3 * Real.cos (t/3)
  have hm : Measurable (fun p : ℂ × ℂ => (p.2 / p.1).arg) :=
    Complex.measurable_arg.comp (measurable_snd.div measurable_fst)
  have hf : Measurable φ := by dsimp [φ]; fun_prop
  change ∫ p, φ ((p.2 / p.1).arg) ∂Γ = _
  rw [← integral_map hm.aemeasurable hf.aestronglyMeasurable, gaussian_ratio_arg_law,
    integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal Real.two_pi_pos.le,
    ← intervalIntegral.integral_of_le (neg_le_self Real.pi_pos.le)]
  dsimp [φ]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_div Real.cos
    (by norm_num : (3:ℝ) ≠ 0), integral_cos, neg_div, Real.sin_neg, Real.sin_pi_div_three]
  simp only [smul_eq_mul]
  ring

private theorem cos_third_abs (t : ℝ) : Real.cos (|t|/3) = Real.cos (t/3) := by
  rw [← Real.cos_abs (t/3), abs_div]
  norm_num

theorem gaussian_ratio_ae_score_ne (s : ℝ) :
    ∀ᵐ p ∂Γ, 3 * Real.cos ((p.2/p.1).arg/3) ≠ s := by
  let a := 3 * Real.arccos (s/3)
  filter_upwards [ratio_ae_arg_ne a, ratio_ae_arg_ne (-a)] with p h₁ h₂
  intro he
  let t := (p.2/p.1).arg
  have ht : |t| ≤ Real.pi := Complex.abs_arg_le_pi _
  have hc : Real.cos (|t|/3) = s/3 := by rw [cos_third_abs]; linarith
  have hinv := Real.arccos_cos (show 0 ≤ |t|/3 by positivity)
    (show |t|/3 ≤ Real.pi by linarith [Real.pi_pos])
  rw [hc] at hinv
  by_cases hp : 0 ≤ t
  · apply h₁
    rw [abs_of_nonneg hp] at hinv
    change t = 3 * Real.arccos (s/3)
    linarith
  · apply h₂
    rw [abs_of_neg (lt_of_not_ge hp)] at hinv
    change t = -(3 * Real.arccos (s/3))
    linarith

/-- Survival function of the limiting triangle score throughout its support. -/
theorem gaussian_ratio_score_tail (s : ℝ) (hlo : 3/2 ≤ s) (hhi : s ≤ 3) :
    Γ {p | s ≤ 3 * Real.cos ((p.2/p.1).arg/3)} =
      ENNReal.ofReal (3 * Real.arccos (s/3) / Real.pi) := by
  let a := 3 * Real.arccos (s/3)
  have ha : 0 ≤ a := mul_nonneg (by norm_num) (Real.arccos_nonneg _)
  have hsr : Real.cos (Real.arccos (s/3)) = s/3 := Real.cos_arccos (by linarith) (by linarith)
  have hap : a ≤ Real.pi := by
    have h := Real.arccos_le_arccos (show Real.cos (Real.pi/3) ≤ s/3 by
      rw [Real.cos_pi_div_three]; linarith)
    rw [Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])] at h
    dsimp [a]; linarith
  let f := fun p : ℂ × ℂ => (p.2/p.1).arg
  have hm : Measurable f := Complex.measurable_arg.comp (measurable_snd.div measurable_fst)
  have he : {p | s ≤ 3 * Real.cos ((p.2/p.1).arg/3)} = f ⁻¹' Icc (-a) a := by
    ext p
    let t := f p
    have ht : |t| ≤ Real.pi := Complex.abs_arg_le_pi _
    change (s ≤ 3 * Real.cos (t/3)) ↔ -a ≤ t ∧ t ≤ a
    rw [← abs_le, ← cos_third_abs]
    calc
      _ ↔ Real.cos (Real.arccos (s/3)) ≤ Real.cos (|t|/3) := by
        rw [hsr]; constructor <;> intro h <;> linarith
      _ ↔ |t|/3 ≤ Real.arccos (s/3) := Real.strictAntiOn_cos.le_iff_ge
        ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩ ⟨by positivity, by linarith [Real.pi_pos]⟩
      _ ↔ _ := by dsimp [a]; constructor <;> intro h <;> linarith
  rw [he, ← Measure.map_apply hm measurableSet_Icc, show Γ.map f = _ from gaussian_ratio_arg_law,
    Measure.smul_apply, smul_eq_mul, Measure.restrict_congr_set Ioc_ae_eq_Icc,
    Measure.restrict_apply measurableSet_Icc, inter_eq_left.mpr (Icc_subset_Icc (neg_le_neg hap) hap),
    Real.volume_Icc, sub_neg_eq_add, mul_comm, ← div_eq_mul_inv, ← ENNReal.ofReal_div_of_pos Real.two_pi_pos]
  congr 1
  dsimp [a]
  ring

end
end PhaseLinking
