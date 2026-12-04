import HodgeFermatMartinelliLocalDiagonal
import HodgeFermatMartinelliDiagonal
import Mathlib.MeasureTheory.Function.Jacobian

/-! Transport of the flat diagonal mass under a change of real coordinates.
The Jacobian acts on the entire top-degree integrand. -/
namespace OMA.FermatFourfold.Pham.Martinelli
open Filter MeasureTheory Set
open scoped Topology
noncomputable section

/-- The regularized density with center `a` tends to point evaluation there. -/
theorem tendsto_normalizedDensity_at (a : V) {φ : V → ℂ} (hφ : Continuous φ)
    (hs : HasCompactSupport φ) :
    Tendsto (fun ε : ℝ => ∫ z, normalizedDensity ε (z - a) • φ z) (𝓝[>] 0) (𝓝 (φ a)) := by
  obtain ⟨C, hC⟩ := hs.exists_bound_of_continuous hφ
  have hc : Continuous (fun z : V => φ (z + a)) := hφ.comp (continuous_id.add continuous_const)
  have ht := tendsto_normalizedDensity hc (fun z : V => hC (z + a))
  simp only [zero_add] at ht
  apply ht.congr
  intro ε
  simpa only [add_sub_cancel_right] using
    (integral_add_right_eq_self (fun z : V => normalizedDensity ε (z - a) • φ z) a)

/-- Each transported singular coefficient paired with a compactly supported
continuous function is absolutely integrable, including at the center. -/
theorem integrableOn_coefficient_changeCoordinates {f : V → V} {U : Set V}
    (hU : MeasurableSet U) (hf : InjOn f U) (hd : ∀ z ∈ U, DifferentiableAt ℝ f z)
    (b : V) (i : Fin 4) {ψ : V → ℂ} (hψ : Continuous ψ) (hs : HasCompactSupport ψ) :
    IntegrableOn (fun z => |(fderiv ℝ f z).det| • (coefficient i (f z - b) * ψ (f z))) U := by
  apply (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hU
    (fun z hz => (hd z hz).hasFDerivAt.hasFDerivWithinAt) hf
    (fun y => coefficient i (y - b) * ψ y)).mp
  have hc : Continuous (fun z : V => ψ (z + b)) := hψ.comp (continuous_id.add continuous_const)
  have hs' : HasCompactSupport (fun z : V => ψ (z + b)) := hs.comp_homeomorph (Homeomorph.addRight b)
  have h := (coefficient_locallyIntegrable i).integrable_smul_right_of_hasCompactSupport hc hs'
  have hi : Integrable (fun z : V => coefficient i (z - b) * ψ z) := by
    simpa only [sub_add_cancel, smul_eq_mul] using h.comp_sub_right b
  exact hi.integrableOn

/-- A change of variables for each coefficient of the distributional pairing.
The test and its Wirtinger derivative are expressed in the target coordinates. -/
theorem distributional_divergence_changeCoordinates {f : V → V} {U : Set V}
    (hU : MeasurableSet U) (hf : InjOn f U) (hd : ∀ z ∈ U, DifferentiableAt ℝ f z)
    (a : V) {φ : V → ℂ} (hφ : ContDiff ℝ 1 φ) (hs : HasCompactSupport φ)
    (ht : tsupport φ ⊆ f '' U) :
    -(6 / (Real.pi : ℂ)^4) * (∑ i, ∫ z in U, |(fderiv ℝ f z).det| •
      (coefficient i (f z - f a) * wirtinger φ (f z) i)) = φ (f a) := by
  convert distributional_divergence_on (f '' U) (f a) hφ hs ht using 2
  apply Finset.sum_congr rfl
  intro i _
  exact (integral_image_eq_integral_abs_det_fderiv_smul volume hU
    (fun z hz => (hd z hz).hasFDerivAt.hasFDerivWithinAt) hf
    (fun y => coefficient i (y - f a) * wirtinger φ y i)).symm

/-- For a positive real Jacobian the transported current has the same signed
coefficient. This is the form used for holomorphic chart transitions. -/
theorem distributional_divergence_changeCoordinates_pos {f : V → V} {U : Set V}
    (hU : MeasurableSet U) (hf : InjOn f U) (hd : ∀ z ∈ U, DifferentiableAt ℝ f z)
    (hdet : ∀ z ∈ U, 0 < (fderiv ℝ f z).det) (a : V) {φ : V → ℂ}
    (hφ : ContDiff ℝ 1 φ) (hs : HasCompactSupport φ) (ht : tsupport φ ⊆ f '' U) :
    -(6 / (Real.pi : ℂ)^4) * (∑ i, ∫ z in U, (fderiv ℝ f z).det •
      (coefficient i (f z - f a) * wirtinger φ (f z) i)) = φ (f a) := by
  rw [← distributional_divergence_changeCoordinates hU hf hd a hφ hs ht]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply setIntegral_congr_fun hU
  intro z hz
  simp [abs_of_pos (hdet z hz)]

/-- Weak convergence of the pulled-back regularized measures with the
Jacobian kept inside the integral. -/
theorem tendsto_normalizedDensity_changeCoordinates {f : V → V} {U : Set V}
    (hU : MeasurableSet U) (hf : InjOn f U) (hd : ∀ z ∈ U, DifferentiableAt ℝ f z)
    (a : V) {φ : V → ℂ} (hφ : Continuous φ) (hs : HasCompactSupport φ)
    (ht : tsupport φ ⊆ f '' U) :
    Tendsto (fun ε : ℝ => ∫ z in U, |(fderiv ℝ f z).det| •
      (normalizedDensity ε (f z - f a) • φ (f z))) (𝓝[>] 0) (𝓝 (φ (f a))) := by
  apply (tendsto_normalizedDensity_at (f a) hφ hs).congr
  intro ε
  calc
    _ = ∫ y in f '' U, normalizedDensity ε (y - f a) • φ y := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro y hy
      simp [image_eq_zero_of_notMem_tsupport (fun h => hy (ht h))]
    _ = _ := integral_image_eq_integral_abs_det_fderiv_smul volume hU
      (fun z hz => (hd z hz).hasFDerivAt.hasFDerivWithinAt) hf
      (fun y => normalizedDensity ε (y - f a) • φ y)

end
end OMA.FermatFourfold.Pham.Martinelli
