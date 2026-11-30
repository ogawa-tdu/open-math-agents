import Mathlib

/-! Raw circular Gaussian observations and the optimized phase-linking score. -/

namespace PhaseLinking

open MeasureTheory ProbabilityTheory
open scoped ComplexConjugate
noncomputable section

abbrev Observations (n m : ℕ) := (Fin n × Fin m × Fin 2) → ℝ
abbrev Edge (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

/-- Each real and imaginary component has variance one half; all are independent. -/
def noiseLaw (n m : ℕ) : Measure (Observations n m) :=
  Measure.pi fun _ => gaussianReal 0 (1 / 2)

instance (n m : ℕ) : IsProbabilityMeasure (noiseLaw n m) := by
  unfold noiseLaw
  infer_instance

def observation {n m : ℕ} (z : Observations n m) (i : Fin n) (k : Fin m) : ℂ :=
  ⟨z (i, k, 0), z (i, k, 1)⟩

/-- Multiplication by the positive sample normalization leaves each argument unchanged. -/
def gram {n m : ℕ} (z : Observations n m) (i j : Fin n) : ℂ :=
  ∑ k, observation z i k * conj (observation z j k)

def weightedScore {n m : ℕ} (w : Edge n → ℝ) (z : Observations n m)
    (θ : Fin n → ℝ) : ℝ :=
  ∑ e, w e * Real.cos ((gram z e.val.1 e.val.2).arg - (θ e.val.1 - θ e.val.2))

def optimizedScore {n m : ℕ} (w : Edge n → ℝ) (z : Observations n m) : ℝ :=
  sSup (Set.range (weightedScore w z))

theorem one_sample_isGreatest {n : ℕ} (w : Edge n → ℝ) (hw : ∀ e, 0 ≤ w e)
    (z : Observations n 1) (hz : ∀ i, observation z i 0 ≠ 0) :
    IsGreatest (Set.range (weightedScore w z)) (∑ e, w e) := by
  constructor
  · refine ⟨fun i => (observation z i 0).arg, Finset.sum_congr rfl ?_⟩
    intro e _
    let a := observation z e.val.1 0
    let b := observation z e.val.2 0
    have ha : a ≠ 0 := hz _
    have hb : conj b ≠ 0 := by simpa [b] using hz e.val.2
    have harg : (((a * conj b).arg - (a.arg - b.arg) : ℝ) : Real.Angle) = 0 := by
      rw [Real.Angle.coe_sub, Real.Angle.coe_sub, Complex.arg_mul_coe_angle ha hb,
        Complex.arg_conj_coe_angle]
      abel
    have hc : Real.cos ((a * conj b).arg - (a.arg - b.arg)) = 1 := by
      simpa only [Real.Angle.cos_coe, Real.Angle.cos_zero] using congrArg Real.Angle.cos harg
    change w e * Real.cos ((gram z e.val.1 e.val.2).arg - (a.arg - b.arg)) = w e
    simpa [gram, a, b] using congrArg (fun t : ℝ => w e * t) hc
  · rintro x ⟨θ, rfl⟩
    apply Finset.sum_le_sum
    intro e _
    exact mul_le_of_le_one_right (hw e) (Real.cos_le_one _)

theorem ae_observations_ne_zero (n m : ℕ) :
    ∀ᵐ z ∂noiseLaw n m, ∀ i k, observation z i k ≠ 0 := by
  have : NullSingletonClass (gaussianReal 0 (1 / 2)) :=
    nullSingletonClass_gaussianReal (by norm_num)
  apply ae_all_iff.mpr
  intro i
  apply ae_all_iff.mpr
  intro k
  filter_upwards [Measure.ae_eval_ne (fun _ : Fin n × Fin m × Fin 2 =>
    gaussianReal 0 (1 / 2)) (i, k, 0) 0] with z hz
  exact fun h => hz (congrArg Complex.re h)

/-- Exact answer to the pure-noise expected-score question for one sample, all weights
and any number of channels. -/
theorem expected_optimizedScore_one_sample {n : ℕ} (w : Edge n → ℝ) (hw : ∀ e, 0 ≤ w e) :
    ∫ z, optimizedScore w z ∂noiseLaw n 1 = ∑ e, w e := by
  have h : (fun z => optimizedScore w z) =ᵐ[noiseLaw n 1] fun _ => ∑ e, w e := by
    filter_upwards [ae_observations_ne_zero n 1] with z hz
    exact (one_sample_isGreatest w hw z (fun i => hz i 0)).csSup_eq
  rw [integral_congr_ae h]
  simp

end
end PhaseLinking
