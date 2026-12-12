import HodgeFermatResidueMartinelli
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # Lebesgue mass of the regularized Bochner–Martinelli density on ℂ⁴ -/
namespace OMA.FermatFourfold.Pham.Martinelli

open MeasureTheory Filter Set
open scoped Topology
noncomputable section

private abbrev Axis := Fin 4 ⊕ Fin 4
private abbrev E := EuclideanSpace ℝ Axis

/-- Real and imaginary parts form eight orthogonal real coordinates. -/
private def realCoordinates : V ≃ᵐ E :=
  (MeasurableEquiv.piCongrRight (fun _ : Fin 4 => Complex.measurableEquivRealProd)).trans
    ((MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin 4)).trans
      ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Axis => ℝ)).symm.trans
        (MeasurableEquiv.toLp 2 (Axis → ℝ))))

private theorem realCoordinates_preserving : MeasurePreserving realCoordinates :=
  (volume_preserving_pi (fun _ : Fin 4 => Complex.volume_preserving_equiv_real_prod)).trans
    ((volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin 4)).trans
      ((volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Axis => ℝ)).trans
        (PiLp.volume_preserving_toLp Axis)))

private theorem realCoordinates_norm_sq (z : V) : ‖realCoordinates z‖ ^ 2 = radiusSq z := by
  rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type]
  change (∑ i, (z i).re ^ 2) + (∑ i, (z i).im ^ 2) = ∑ i, ‖z i‖ ^ 2
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  linarith [Complex.sq_norm_sub_sq_re (z i)]

private theorem radial_mass (ε : ℝ) (hε : 0 < ε) :
    (∫ r in Ioi (0 : ℝ), r ^ 7 * (4 * ε / (r ^ 2 + ε) ^ 5)) = 1 / 2 := by
  let F : ℝ → ℝ := fun r => (r ^ 2 / (r ^ 2 + ε)) ^ 4 / 2
  have hd (r : ℝ) : HasDerivAt F (r ^ 7 * (4 * ε / (r ^ 2 + ε) ^ 5)) r := by
    have hn : r ^ 2 + ε ≠ 0 := by positivity
    have h := (((hasDerivAt_pow 2 r).div ((hasDerivAt_pow 2 r).add_const ε) hn).pow 4).div_const 2
    convert h using 1 <;> first | rfl | (dsimp; field_simp; ring)
  have htop : Tendsto (fun r : ℝ => r ^ 2 + ε) atTop atTop :=
    tendsto_atTop_mono (fun r => le_add_of_nonneg_right hε.le)
      (tendsto_pow_atTop (by decide : 2 ≠ 0))
  have hratio : Tendsto (fun r : ℝ => r ^ 2 / (r ^ 2 + ε)) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (htop.const_div_atTop (r := ε))
    simp only [sub_zero] at h
    apply h.congr
    intro r
    have hn : r ^ 2 + ε ≠ 0 := by positivity
    field_simp
    ring
  have hlim : Tendsto F atTop (𝓝 (1 / 2)) := by simpa [F] using (hratio.pow 4).div_const 2
  have h := integral_Ioi_of_hasDerivAt_of_nonneg' (fun r (_ : r ∈ Ici (0 : ℝ)) => hd r)
    (fun r (hr : 0 < r) => by positivity) hlim
  simpa [F] using h

/-- The mass with respect to product Lebesgue measure is independent of the regularizer. -/
theorem mass_integral (ε : ℝ) (hε : 0 < ε) :
    (∫ z : V, 4 * ε / (radiusSq z + ε) ^ 5) = Real.pi ^ 4 / 6 := by
  let f : ℝ → ℝ := fun r => 4 * ε / (r ^ 2 + ε) ^ 5
  have hd : Module.finrank ℝ E = 8 := by simp [E, Axis]
  have hb := InnerProductSpace.volume_ball_of_dim_even (k := 4) hd (0 : E) (1 : ℝ)
  have hb' : (volume : Measure E).real (Metric.ball 0 1) = Real.pi ^ 4 / 24 := by
    rw [Measure.real, hb]
    norm_num [Nat.factorial, ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi ^ 4 / 24)]
  calc
    _ = ∫ z : V, f ‖realCoordinates z‖ := by simp only [f, realCoordinates_norm_sq]
    _ = ∫ x : E, f ‖x‖ := realCoordinates_preserving.integral_comp
      realCoordinates.measurableEmbedding (fun x => f ‖x‖)
    _ = _ := by
      rw [integral_fun_norm_addHaar volume, hd, hb']
      norm_num [f, smul_eq_mul, radial_mass ε hε]
      ring

/-- Integrability follows in particular from the strictly positive finite Bochner integral. -/
theorem mass_integrable (ε : ℝ) (hε : 0 < ε) :
    Integrable (fun z : V => 4 * ε / (radiusSq z + ε) ^ 5) volume := by
  by_contra h
  have he := mass_integral ε hε
  rw [integral_undef h] at he
  have hp : 0 < Real.pi ^ 4 / 6 := by positivity
  linarith

end
end OMA.FermatFourfold.Pham.Martinelli
