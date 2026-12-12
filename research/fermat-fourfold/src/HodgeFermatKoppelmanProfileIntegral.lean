import HodgeFermatKoppelmanSmoothProfileIntegral

namespace OMA.FermatFourfold.Pham.KoppelmanOff
open ResidueCharts Martinelli MeasureTheory Metric
noncomputable section

/-- A smooth directional profile times the integrable radial singularity
has a C¹ integral in the moving target. -/
theorem profileIntegral_C1 {x : V} (P : V × (V × V) → ℂ)
    (hP : ∀ u ∈ sphere (0:V) 1, ContDiffAt ℝ 1 P (x,x,u)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ r : ℝ, 0 < r → r ≤ ε →
      ContDiffAt ℝ 1 (fun y => ∫ h in ball (0:V) r,
        (‖h‖^7)⁻¹ • P (y,y+h,‖h‖⁻¹ • h)) x :=
  profileIntegral_CN 1 P hP

end
end OMA.FermatFourfold.Pham.KoppelmanOff
