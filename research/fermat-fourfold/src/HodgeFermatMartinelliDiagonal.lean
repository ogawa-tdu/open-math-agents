import HodgeFermatMartinelliWeakLimit
import HodgeFermatMartinelliMass
import HodgeFermatMartinelliRegularized

/-! Exact mass and convergence to evaluation at zero for the normalized
Bochner–Martinelli divergence on four complex coordinates with product volume. -/
namespace OMA.FermatFourfold.Pham.Martinelli
open Filter MeasureTheory
open scoped Topology
noncomputable section

theorem normalizedDensity_integrable {ε : ℝ} (hε : 0 < ε) :
    Integrable (normalizedDensity ε) :=
  (mass_integrable ε hε).const_mul _

theorem integral_normalizedDensity {ε : ℝ} (hε : 0 < ε) :
    (∫ z, normalizedDensity ε z) = 1 := by
  simp only [normalizedDensity, regularizedDensity, integral_const_mul, mass_integral ε hε]
  field_simp [Real.pi_ne_zero]

/-- The normalized kernel evaluates bounded continuous tests at the origin in the limit. -/
theorem tendsto_normalizedDensity {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] {φ : V → G} (hφ : Continuous φ) {C : ℝ} (hb : ∀ z, ‖φ z‖ ≤ C) :
    Tendsto (fun ε => ∫ z, normalizedDensity ε z • φ z) (𝓝[>] (0 : ℝ)) (𝓝 (φ 0)) :=
  tendsto_normalizedDensity_of_bounded (normalizedDensity_integrable one_pos)
    (integral_normalizedDensity one_pos) hφ hb

/-- A compactly supported complex test may be paired directly with the sum of the
four Wirtinger derivatives. The factor outside the integral is for Lebesgue volume. -/
theorem tendsto_integral_wirtinger {φ : V → ℂ} (hφ : Continuous φ) (hs : HasCompactSupport φ) :
    Tendsto (fun ε : ℝ => (6 / (Real.pi : ℂ)^4) *
      ∫ z : V, (∑ i, wirtinger (regularizedCoefficient ε i) z i) * φ z)
      (𝓝[>] 0) (𝓝 (φ 0)) := by
  apply (tendsto_normalizedDensity_of_integral_one (normalizedDensity_integrable one_pos)
    (integral_normalizedDensity one_pos) hφ hs).congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact .of_forall fun z => by
    dsimp only
    rw [regularized_sum_wirtinger ε hε z]
    simp [normalizedDensity, regularizedDensity, Complex.real_smul, mul_assoc]

end
end OMA.FermatFourfold.Pham.Martinelli
