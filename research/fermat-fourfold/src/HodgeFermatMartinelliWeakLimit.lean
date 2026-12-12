import HodgeFermatMartinelliDensity
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Weak convergence of the normalized regularization from its unit-scale mass. -/
namespace OMA.FermatFourfold.Pham.Martinelli
open Filter MeasureTheory
open scoped Topology
noncomputable section

theorem radiusSq_real_smul (t : ℝ) (z : V) : radiusSq (t • z) = t^2 * radiusSq z := by
  simp [radiusSq, Real.norm_eq_abs, mul_pow, Finset.mul_sum]

/-- The eighth power is the real Jacobian of dilation on four complex coordinates. -/
theorem normalizedDensity_dilation {t : ℝ} (ht : 0 < t) (z : V) :
    t^8 * normalizedDensity (t^2) (t • z) = normalizedDensity 1 z := by
  have hr : radiusSq z + 1 ≠ 0 := by linarith [radiusSq_nonneg z]
  unfold normalizedDensity regularizedDensity
  rw [radiusSq_real_smul, show t^2 * radiusSq z + t^2 = t^2 * (radiusSq z + 1) by ring,
    mul_pow]
  field_simp [ht.ne', hr]

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem integral_normalizedDensity_dilate (φ : V → G) {t : ℝ} (ht : 0 < t) :
    (∫ z, normalizedDensity (t^2) z • φ z) = ∫ z, normalizedDensity 1 z • φ (t • z) := by
  let F := fun z => normalizedDensity (t^2) z • φ z
  have h := Measure.integral_comp_smul_of_nonneg (volume : Measure V) F t (hR := ht.le)
  rw [real_dimension] at h
  calc
    _ = t^8 • ∫ z, F (t • z) := by
      rw [h, smul_smul, mul_inv_cancel₀ (pow_ne_zero _ ht.ne'), one_smul]
    _ = _ := by
      rw [← integral_smul]
      apply integral_congr_ae
      exact .of_forall fun z => by simp only [F, smul_smul, normalizedDensity_dilation ht]

variable [CompleteSpace G]

/-- Dilated probability densities test all bounded continuous functions at the origin. -/
theorem tendsto_normalizedDensity_of_bounded (hI : Integrable (normalizedDensity 1))
    (hmass : (∫ z, normalizedDensity 1 z) = 1) {φ : V → G} (hφ : Continuous φ)
    {C : ℝ} (hC : ∀ z, ‖φ z‖ ≤ C) :
    Tendsto (fun ε => ∫ z, normalizedDensity ε z • φ z) (𝓝[>] (0 : ℝ)) (𝓝 (φ 0)) := by
  have hlim : Tendsto (fun ε : ℝ => ∫ z, normalizedDensity 1 z • φ (ε.sqrt • z))
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ z, normalizedDensity 1 z • φ 0)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun z => normalizedDensity 1 z * C)
    · apply Filter.Eventually.of_forall
      intro ε
      have hc : Continuous (fun z : V => φ (Real.sqrt ε • z)) :=
        hφ.comp (continuous_const_smul (Real.sqrt ε))
      exact hI.aestronglyMeasurable.smul hc.aestronglyMeasurable
    · exact .of_forall fun ε => .of_forall fun z => by
        rw [norm_smul, Real.norm_of_nonneg (normalizedDensity_nonneg (by norm_num) z)]
        exact mul_le_mul_of_nonneg_left (hC _) (normalizedDensity_nonneg (by norm_num) _)
    · exact hI.mul_const C
    · apply Filter.Eventually.of_forall
      intro z
      have hc : Continuous (fun ε : ℝ => normalizedDensity 1 z • φ (ε.sqrt • z)) :=
        continuous_const.smul (hφ.comp (Real.continuous_sqrt.smul continuous_const))
      simpa using hc.continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  rw [integral_smul_const, hmass, one_smul] at hlim
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have h := integral_normalizedDensity_dilate φ (Real.sqrt_pos.2 hε)
  simpa only [Real.sq_sqrt (le_of_lt hε)] using h.symm

theorem tendsto_normalizedDensity_of_integral_one (hI : Integrable (normalizedDensity 1))
    (hmass : (∫ z, normalizedDensity 1 z) = 1) {φ : V → G} (hφ : Continuous φ)
    (hcompact : HasCompactSupport φ) :
    Tendsto (fun ε => ∫ z, normalizedDensity ε z • φ z) (𝓝[>] (0 : ℝ)) (𝓝 (φ 0)) := by
  obtain ⟨C, hC⟩ := hcompact.exists_bound_of_continuous hφ
  exact tendsto_normalizedDensity_of_bounded hI hmass hφ hC

end
end OMA.FermatFourfold.Pham.Martinelli
