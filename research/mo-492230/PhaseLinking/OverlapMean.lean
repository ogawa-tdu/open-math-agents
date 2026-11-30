import PhaseLinking.GaussianCoordinates

/-! The expected overlap of independent complex Gaussian directions in any dimension. -/

namespace PhaseLinking

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Interval InnerProductSpace

noncomputable section

local instance : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos

private abbrev ExpFamily (n : ℕ) := Measure.pi (fun _ : Fin n => expMeasure 1)

private theorem expFamily_pos (n : ℕ) : ∀ᵐ x ∂ExpFamily n, ∀ i, 0 < x i := by
  apply ae_all_iff.mpr
  intro i
  exact (measurePreserving_eval (fun _ : Fin n => expMeasure 1) i).quasiMeasurePreserving.tendsto_ae
    exp_one_ae_pos

private theorem expFamily_laplace (n : ℕ) {k : ℝ} (hk : 0 ≤ k) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (-(k * ∑ i, x i))) ∂ExpFamily n =
      ENNReal.ofReal ((1 / (1+k)) ^ n) := by
  let f := fun (x : ℝ) => Real.exp (-(k*x))
  have hf : Integrable f (expMeasure 1) := by
    refine (integrable_const (μ := expMeasure 1) (1 : ℝ)).mono' (by dsimp [f]; fun_prop) ?_
    filter_upwards [exp_one_ae_pos] with x hx
    simpa only [f, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using
      Real.exp_le_one_iff.mpr (by nlinarith : -(k*x) ≤ 0)
  have hi : ∫ x, f x ∂expMeasure 1 = 1 / (1+k) := by
    have h := exponential_laplace hk
    rw [← ofReal_integral_eq_lintegral_ofReal hf (ae_of_all _ fun _ => (Real.exp_pos _).le)] at h
    have h' := congrArg ENNReal.toReal h
    rw [ENNReal.toReal_ofReal (show 0 ≤ ∫ x, f x ∂expMeasure 1 from
      integral_nonneg fun _ => (Real.exp_pos _).le),
      ENNReal.toReal_ofReal (show 0 ≤ 1 / (1+k) by positivity)] at h'
    exact h'
  have he (x : Fin n → ℝ) : Real.exp (-(k * ∑ i, x i)) = ∏ i, f (x i) := by
    simp [f, Finset.mul_sum, ← Real.exp_sum, Finset.sum_neg_distrib]
  simp_rw [he]
  rw [← ofReal_integral_eq_lintegral_ofReal
    (Integrable.fintype_prod (fun _ : Fin n => hf))
    (ae_of_all _ fun x => Finset.prod_nonneg (fun i _ => (Real.exp_pos _).le)),
    integral_fintype_prod_eq_prod]
  simp [hi]

private theorem expFamily_fraction_tail (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1) :
    ExpFamily (n+1) {x | t < x 0 / ∑ i, x i} = ENNReal.ofReal ((1-t)^n) := by
  let s := {p : ℝ × (Fin n → ℝ) | t < p.1 / (p.1 + ∑ i, p.2 i)}
  let k := t / (1-t)
  have hsub : 0 < 1-t := by linarith
  have hk : 0 ≤ k := div_nonneg ht hsub.le
  have hms : MeasurableSet s := by dsimp [s]; apply measurableSet_lt <;> fun_prop
  have hs : ExpFamily (n+1) {x | t < x 0 / ∑ i, x i} =
      ((expMeasure 1).prod (ExpFamily n)) s := by
    rw [← (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => expMeasure 1) 0).measure_preimage hms.nullMeasurableSet]
    apply congrArg (ExpFamily (n+1))
    ext x
    change (t < x 0 / ∑ i, x i) ↔ t < x 0 / (x 0 + ∑ i : Fin n, x ((0 : Fin (n+1)).succAbove i))
    simp [Fin.sum_univ_succ]
  rw [hs, Measure.prod_apply_symm hms]
  calc
    _ = ∫⁻ x, ENNReal.ofReal (Real.exp (-(k * ∑ i, x i))) ∂ExpFamily n := by
      apply lintegral_congr_ae
      filter_upwards [expFamily_pos n] with x hx
      have hx' : 0 ≤ ∑ i, x i := Finset.sum_nonneg (fun i _ => (hx i).le)
      rw [← exp_one_Ioi (mul_nonneg hk hx')]
      apply measure_congr
      filter_upwards [exp_one_ae_pos] with y hy
      apply propext
      change (t < y / (y + ∑ i, x i)) ↔ k * (∑ i, x i) < y
      rw [lt_div_iff₀ (add_pos_of_pos_of_nonneg hy hx')]
      dsimp [k]
      rw [div_mul_eq_mul_div, div_lt_iff₀ hsub]
      constructor <;> intro h <;> linarith
    _ = _ := by
      rw [expFamily_laplace n hk]
      have h : 1 / (1 + k) = 1-t := by dsimp [k]; field_simp; ring
      rw [h]

/-- The average absolute normalized projection in complex dimension `n+1`. -/
def overlapMean (n : ℕ) : ℝ := ∫ s in (0:ℝ)..1, (1 - s^2)^n

@[simp] theorem overlapMean_zero : overlapMean 0 = 1 := by simp [overlapMean]

theorem overlapMean_succ (n : ℕ) :
    overlapMean (n+1) = (2*(n:ℝ)+2)/(2*n+3) * overlapMean n := by
  let g := fun t : ℝ => (1-t^2)
  have hd (t : ℝ) : HasDerivAt (fun x => x * g x ^ (n+1))
      ((2*(n:ℝ)+3)*g t^(n+1) - (2*n+2)*g t^n) t := by
    have h := (hasDerivAt_id t).mul (((hasDerivAt_const t (1:ℝ)).sub ((hasDerivAt_id t).pow 2)).pow (n+1))
    convert h using 1 <;> try rfl
    change (2*(n:ℝ)+3)*(1-t^2)^(n+1) - (2*n+2)*(1-t^2)^n =
      1*(1-t^2)^(n+1) + t*((↑(n+1) : ℝ)*(1-t^2)^(n+1-1)*(0-2*t^(2-1)*1))
    simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, one_mul,
      Nat.reduceSub, pow_one, mul_one, zero_sub, pow_succ (1-t^2) n]
    ring
  have hc (j : ℕ) : IntervalIntegrable (fun t => g t ^ j) volume 0 1 :=
    (by dsimp [g]; fun_prop : Continuous (fun t => g t ^ j)).intervalIntegrable ..
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (((hc (n+1)).const_mul _).sub ((hc n).const_mul _))
  rw [intervalIntegral.integral_sub ((hc (n+1)).const_mul _) ((hc n).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h
  simp [g] at h
  unfold overlapMean
  rw [div_mul_eq_mul_div, eq_div_iff (by positivity : 2*(n:ℝ)+3 ≠ 0)]
  linarith

@[simp] theorem overlapMean_one : overlapMean 1 = 2/3 := by norm_num [overlapMean_succ]

theorem overlapMean_pos (n : ℕ) : 0 < overlapMean n := by
  induction n with
  | zero => simp
  | succ n ih => rw [overlapMean_succ]; positivity

private theorem energy_vector_law (n : ℕ) :
    (stdGaussian (EuclideanSpace ℂ (Fin n))).map (fun z i => ‖z i‖^2 / 2) = ExpFamily n := by
  rw [← stdComplexVec_eq_product, Measure.map_map]
  pick_goal 2
  · fun_prop
  pick_goal 2
  · exact (MeasurableEquiv.toLp 2 _).measurable
  change (Measure.pi fun _ : Fin n => stdGaussian ℂ).map
    (fun x i => ‖x i‖^2 / 2) = _
  have h := Measure.pi_map_pi (μ := fun _ : Fin n => stdGaussian ℂ)
    (f := fun _ : Fin n => fun z : ℂ => ‖z‖^2/2) (fun _ => by fun_prop)
  simpa only [half_sq_norm_stdGaussian] using h

theorem gaussian_coordinate_fraction_tail (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1) :
    (stdGaussian (EuclideanSpace ℂ (Fin (n+1)))) {z | t < ‖z 0‖^2 / ‖z‖^2} =
      ENNReal.ofReal ((1-t)^n) := by
  rw [← expFamily_fraction_tail n ht ht', ← energy_vector_law, Measure.map_apply (by fun_prop)
    (by apply measurableSet_lt <;> fun_prop)]
  apply congrArg (stdGaussian _)
  ext z
  change (t < ‖z 0‖^2 / ‖z‖^2) ↔ t < (‖z 0‖^2/2) / ∑ i, ‖z i‖^2/2
  rw [← Finset.sum_div, div_div_div_cancel_right₀ (by norm_num : (2:ℝ) ≠ 0),
    EuclideanSpace.norm_sq_eq]

private theorem exists_basis_first {n : ℕ} (x : EuclideanSpace ℂ (Fin (n+1))) (hx : ‖x‖ = 1) :
    ∃ b : OrthonormalBasis (Fin (n+1)) ℂ (EuclideanSpace ℂ (Fin (n+1))), b 0 = x := by
  let s : Set (Fin (n+1)) := {0}
  let f : Fin (n+1) → EuclideanSpace ℂ (Fin (n+1)) := fun _ => x
  have h : Orthonormal ℂ (s.domRestrict f) := by
    constructor
    · exact fun _ => hx
    · intro i j hij
      exact (hij (Subtype.ext (i.property.trans j.property.symm))).elim
  obtain ⟨b, hb⟩ := h.exists_orthonormalBasis_extension_of_card_eq (by simp)
  exact ⟨b, hb 0 rfl⟩

theorem gaussian_unit_projection_tail {n : ℕ} {x : EuclideanSpace ℂ (Fin (n+1))}
    (hx : ‖x‖ = 1) {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1) :
    (stdGaussian _) {z | t < ‖inner ℂ x z‖^2 / ‖z‖^2} = ENNReal.ofReal ((1-t)^n) := by
  obtain ⟨b, hb⟩ := exists_basis_first x hx
  let e : EuclideanSpace ℂ (Fin (n+1)) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin (n+1)) :=
    { b.repr.toLinearEquiv.restrictScalars ℝ with norm_map' := b.repr.norm_map }
  let A := {z : EuclideanSpace ℂ (Fin (n+1)) | t < ‖z 0‖^2 / ‖z‖^2}
  have he : MeasurePreserving e (stdGaussian _) (stdGaussian _) :=
    ⟨e.continuous.measurable, stdGaussian_map e⟩
  have hs : {z | t < ‖inner ℂ x z‖^2 / ‖z‖^2} = e ⁻¹' A := by
    ext z
    change (t < _) ↔ t < ‖b.repr z 0‖^2 / ‖b.repr z‖^2
    simp [b.repr_apply_apply, hb]
  rw [hs, he.measure_preimage (show MeasurableSet A by dsimp [A]; apply measurableSet_lt <;> fun_prop).nullMeasurableSet]
  exact gaussian_coordinate_fraction_tail n ht ht'

theorem expected_normalized_overlap (n : ℕ) {x : EuclideanSpace ℂ (Fin (n+1))} (hx : x ≠ 0) :
    ∫ y, ‖inner ℂ x y‖ / (‖x‖ * ‖y‖) ∂stdGaussian _ = overlapMean n := by
  let u := ((‖x‖ : ℂ)⁻¹) • x
  have hu : ‖u‖ = 1 := by simp [u, norm_smul, hx]
  let f := fun y => ‖inner ℂ x y‖ / (‖x‖ * ‖y‖)
  let μ := stdGaussian (EuclideanSpace ℂ (Fin (n+1)))
  have hnn (y) : 0 ≤ f y := by dsimp [f]; positivity
  have hle (y) : f y ≤ 1 := by
    by_cases hy : y = 0
    · simp [hy,f]
    · exact (div_le_one (mul_pos (norm_pos_iff.mpr hx) (norm_pos_iff.mpr hy))).mpr
        (norm_inner_le_norm _ _)
  have hi : Integrable f μ := by
    have hm : Measurable f := by dsimp [f]; fun_prop
    refine (integrable_const (μ := μ) (1 : ℝ)).mono' hm.aestronglyMeasurable ?_
    exact ae_of_all _ fun y => by simpa only [Real.norm_eq_abs, abs_of_nonneg (hnn y)] using hle y
  have hf (y) : f y ^ 2 = ‖inner ℂ u y‖^2 / ‖y‖^2 := by
    simp [u, f, mul_pow, div_eq_mul_inv]
    ring
  change ∫ y, f y ∂μ = _
  rw [hi.integral_eq_integral_Ioc_meas_le (ae_of_all _ hnn) (ae_of_all _ hle), overlapMean,
    intervalIntegral.integral_of_le (show (0:ℝ) ≤ 1 by norm_num)]
  apply integral_congr_ae
  have hm := meas_le_ae_eq_meas_lt μ (volume.restrict (Ioc (0:ℝ) 1)) f
  have hne : ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) 1), t ≠ 1 := by
    apply ae_iff.mpr
    simpa only [not_not, ofPred_eq_eq_singleton] using
      (measure_singleton (μ := volume.restrict (Ioc (0:ℝ) 1)) (1:ℝ))
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0:ℝ)) (b := 1)), hm, hne]
    with t ht hmass hne'
  rw [measureReal_def, hmass]
  have hs : {y | t < f y} = {y | t^2 < ‖inner ℂ u y‖^2 / ‖y‖^2} := by
    ext y
    change (t < f y) ↔ t^2 < ‖inner ℂ u y‖^2/‖y‖^2
    rw [← hf]
    exact (sq_lt_sq₀ ht.1.le (hnn y)).symm
  have ht2 : t^2 < 1 := by nlinarith [ht.1, lt_of_le_of_ne ht.2 hne']
  rw [hs, gaussian_unit_projection_tail hu (sq_nonneg _) ht2,
    ENNReal.toReal_ofReal (pow_nonneg (sub_nonneg.mpr ht2.le) n)]

end
end PhaseLinking
