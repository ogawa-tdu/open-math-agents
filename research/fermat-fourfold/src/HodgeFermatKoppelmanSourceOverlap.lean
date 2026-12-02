import HodgeFermatKoppelmanSourceOverlapCore
import HodgeFermatKoppelmanSourceOverlapFrame
import HodgeFermatKoppelmanProjective

/-! Invariance in the integration variable of the Fermat two-point kernel. -/
namespace OMA.FermatFourfold.Pham.KoppelmanOff
open ResidueCharts Martinelli KoppelmanLeray
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 900000

private theorem signedCore (A : ProjectiveChart) (a : V) (z t : Homogeneous)
    (u : Fin 3 → Homogeneous) :
    residueFactor A a * polarizedKernel A.pivot (A.lift a) z t u =
      ((-1:ℂ)^A.pivot.val * residueFactor A a) * sourceCore (A.lift a) z t u := by
  rw [sourceCore_pivot A.pivot (A.lift a) z t u (by simp [ProjectiveChart.lift,fill])]
  have h : ((-1:ℂ)^A.pivot.val) * ((-1:ℂ)^A.pivot.val) = 1 := by rw [← mul_pow]; simp
  linear_combination -(residueFactor A a * polarizedKernel A.pivot (A.lift a) z t u) * h

theorem weighted_polarized_source_overlap (A C : ProjectiveChart) {a : V}
    (ha : a ∈ (A.transition C).source) (z t : Homogeneous) (u : Fin 3 → Homogeneous) :
    (fderiv ℂ (A.transition C) a).det * (residueFactor C (A.transition C a) *
        polarizedKernel C.pivot (C.lift (A.transition C a)) z t u) =
      residueFactor A a * polarizedKernel A.pivot (A.lift a) z t u := by
  have hc : A.liftScale C a ≠ 0 := inv_ne_zero (A.transition_pivot_ne C ha)
  rw [signedCore C, signedCore A, A.lift_transition C ha,sourceCore_scale hc,
    ← mul_assoc,signedResidue_transition A C ha]
  field_simp

/-- The two affine pivot signs and the two weight-three factors cancel.
The remaining multiplier is the holomorphic source Jacobian. -/
theorem lerayChartForm_source_overlap (A C B : ProjectiveChart) {a : V}
    (ha : a ∈ (A.transition C).source) (y : V) :
    (fderiv ℂ (A.transition C) a).det • lerayChartForm C B (A.transition C a) y =
      lerayChartForm A B a y := by
  ext v
  let z := B.lift y
  let u (i : Fin 3) := star (fderiv ℝ B.lift y (v i))
  change _ * ((-6 * residueFactor C (A.transition C a)) *
    polarizedKernel C.pivot (C.lift (A.transition C a)) z (star z) u) =
      (-6 * residueFactor A a) * polarizedKernel A.pivot (A.lift a) z (star z) u
  linear_combination (-6) * weighted_polarized_source_overlap A C ha z (star z) u

/-- A top antiholomorphic input supplies the conjugate determinant. The
full integrand then transforms by the positive real Jacobian for substitution. -/
theorem lerayChartForm_source_density (A C B : ProjectiveChart) {a : V}
    (ha : a ∈ (A.transition C).source) (y : V) {f g : ℂ}
    (hfg : f = star (fderiv ℂ (A.transition C) a).det * g) :
    f • lerayChartForm A B a y =
      (fderiv ℝ (A.transition C) a).det • (g • lerayChartForm C B (A.transition C a) y) := by
  let d := (fderiv ℂ (A.transition C) a).det
  have hd : star d * d = ((fderiv ℝ (A.transition C) a).det : ℂ) := by
    rw [A.transition_real_det C ha, Complex.star_def, ← Complex.normSq_eq_conj_mul_self]
    simp only [Complex.normSq_eq_norm_sq, Complex.ofReal_pow, d]
  rw [← lerayChartForm_source_overlap A C B ha y, hfg]
  ext v
  change (star d * g) * (d * _) = (fderiv ℝ (A.transition C) a).det • (g * _)
  rw [Complex.real_smul,← hd]
  ring

end
end OMA.FermatFourfold.Pham.KoppelmanOff
