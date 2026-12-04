import HodgeFermatKoppelmanExcision
import HodgeFermatKoppelmanFluxFrame

/-! The unit Dirac identity in the target coordinates of a Fermat chart. -/
namespace OMA.FermatFourfold.Pham.KoppelmanOff
open ResidueCharts Martinelli MeasureTheory
noncomputable section

/-- Pairing the four coefficients of the genuine projective (0,3) kernel
with the four Wirtinger derivatives evaluates the test at the fixed source.
The factor 1/π⁴ accompanies the source-first Leray and complementary frames. -/
theorem lerayChartForm_chart_dirac (A : ProjectiveChart) {x : V} (hx : x ∈ A.target)
    {φ : V → ℂ} (hφ : ContDiff ℝ 1 φ) (hs : HasCompactSupport φ) (hsub : tsupport φ ⊆ A.target) :
    (∑ i, ∫ y : V, (1 / (Real.pi : ℂ)^4) *
      (lerayChartForm A A x y (fluxTriple (ContinuousLinearEquiv.refl ℂ V) i) * wirtinger φ y i)) =
      φ x :=
  chart_current_of_flux A hx (ContinuousLinearEquiv.refl ℂ V) _ hφ hs hsub
    (standard_test_flux A hx (hφ.differentiable one_ne_zero))

end
end OMA.FermatFourfold.Pham.KoppelmanOff
