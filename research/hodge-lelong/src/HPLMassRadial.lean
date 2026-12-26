import HPLMassBase

/-! Normalization of the two-dimensional approximate identity by the Haar
polar integration theorem and the fundamental theorem of calculus. -/
noncomputable section
namespace OMA.HodgeLelong
open MeasureTheory Filter Set Metric Complex
open scoped Topology ContDiff

def regularMass (t : ℝ) (z : ℂ) := 2 * t^2 / (t^2 + ‖z‖^2)^2

theorem regularMass_one : Integrable (regularMass 1) ∧
    (∫ z : ℂ, regularMass 1 z) = 2 * Real.pi := by
  let h := fun x : ℝ => 2 / (1+x^2)^2
  let g := fun x : ℝ => -(1+x^2)⁻¹
  have der (x) (_ : x ∈ Ici (0:ℝ)) : HasDerivAt g (x * h x) x := by
    have d := (((hasDerivAt_id' x).pow 2).const_add (1:ℝ)).inv (show 1+x^2 ≠ 0 from by positivity)
    rw [show x * h x = -(-(↑(2:ℕ) * x^((2:ℕ)-1) * 1) / (1+x^2)^2) by
      simp [h]
      ring]
    exact d.neg
  have tend : Tendsto g atTop (𝓝 0) := by
    have t : Tendsto (fun x : ℝ => 1+x^2) atTop atTop :=
      tendsto_atTop_add_const_left _ _ (tendsto_pow_atTop (by norm_num))
    simpa [g] using t.inv_tendsto_atTop.neg
  have pos (x) (hx : x ∈ Ioi (0:ℝ)) : 0 ≤ x * h x := by
    change 0 < x at hx
    unfold h
    positivity
  have e : regularMass 1 = fun z : ℂ => h ‖z‖ := by
    ext1 z
    simp [regularMass,h]
  rw [e,integrable_fun_norm_addHaar volume (f := h),integral_fun_norm_addHaar volume h]
  simp only [Complex.finrank_real_complex, Nat.reduceSub, pow_one, smul_eq_mul]
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' der pos tend,?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' der pos tend]
  simp [g,measureReal_def,two_mul,NNReal.coe_real_pi]

theorem log_norm_on {R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun z : ℂ => Real.log ‖z‖) (ball 0 R) := by
  rw [integrableOn_fun_norm_addHaar volume (f := Real.log)]
  simp only [Complex.finrank_real_complex, Nat.reduceSub, pow_one, smul_eq_mul]
  have e : IntervalIntegrable Real.log volume 0 R :=
    MeromorphicOn.intervalIntegrable_log (f := id) (by intro z _; fun_prop)
  have k := (intervalIntegrable_iff_integrableOn_Icc_of_le hR.le).mp e
  exact (k.continuousOn_mul continuousOn_id isCompact_Icc).mono_set Ioo_subset_Icc_self

end OMA.HodgeLelong
