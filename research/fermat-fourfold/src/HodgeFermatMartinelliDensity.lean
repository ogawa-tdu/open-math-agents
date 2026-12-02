import HodgeFermatResidueMartinelli

/-! The regularized diagonal density and its normalization for ordinary
Lebesgue volume on four complex coordinates. -/
namespace OMA.FermatFourfold.Pham.Martinelli
noncomputable section

def regularizedDensity (ε : ℝ) (z : V) : ℝ := 4 * ε / (radiusSq z + ε)^5

def normalizedDensity (ε : ℝ) (z : V) : ℝ := (6 / Real.pi^4) * regularizedDensity ε z

theorem normalizedDensity_nonneg {ε : ℝ} (hε : 0 ≤ ε) (z : V) :
    0 ≤ normalizedDensity ε z := by
  have := radiusSq_nonneg z
  unfold normalizedDensity regularizedDensity
  positivity

end
end OMA.FermatFourfold.Pham.Martinelli
