import HodgeCellularBoundarySphere

namespace OMA.CellularDisks
open OMA.ProjectorCells
noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private def rescale (L : E ≃L[ℝ] F) (x : E) : F := (‖x‖ / ‖L x‖) • L x

private theorem rescale_norm (L : E ≃L[ℝ] F) (x : E) : ‖rescale L x‖ = ‖x‖ := by
  by_cases hx : x = 0
  · simp [hx,rescale]
  have hL := (map_ne_zero_iff L L.injective).mpr hx
  rw [rescale,norm_smul,Real.norm_eq_abs,abs_of_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _)),
    div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hL)]

private theorem rescale_back (L : E ≃L[ℝ] F) (x : E) : rescale L.symm (rescale L x) = x := by
  by_cases hx : x = 0
  · simp [hx,rescale]
  let c := ‖x‖ / ‖L x‖
  have hL := (map_ne_zero_iff L L.injective).mpr hx
  have hc : 0 < c := div_pos (norm_pos_iff.mpr hx) (norm_pos_iff.mpr hL)
  have back : L.symm (rescale L x) = c • x := by
    change L.symm (c • L x) = _
    rw [map_smul,L.symm_apply_apply]
  change (‖rescale L x‖ / ‖L.symm (rescale L x)‖) • L.symm (rescale L x) = x
  rw [rescale_norm,back,norm_smul,Real.norm_eq_abs,abs_of_pos hc,smul_smul]
  have r : ‖x‖ / (c * ‖x‖) * c = 1 := by field_simp [hc.ne',norm_ne_zero_iff.mpr hx]
  rw [r,one_smul]

private theorem rescale_continuous (L : E ≃L[ℝ] F) : Continuous (rescale L) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x = 0
  · subst x
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε,hε,fun y hy => ?_⟩
    have h0 : rescale L 0 = 0 := by simp [rescale]
    rwa [h0,dist_zero_right,rescale_norm,← dist_zero_right]
  · have hL := (map_ne_zero_iff L L.injective).mpr hx
    exact (continuousAt_id.norm.div L.continuous.continuousAt.norm
      (norm_ne_zero_iff.mpr hL)).smul L.continuous.continuousAt

/-- Rescale each nonzero ray to preserve its norm in the chosen coordinates.
At the origin continuity follows from the norm identity itself. -/
private def radialAmbientEquiv (L : E ≃L[ℝ] F) : E ≃ₜ F where
  toFun := rescale L
  invFun := rescale L.symm
  left_inv := rescale_back L
  right_inv := rescale_back L.symm
  continuous_toFun := rescale_continuous L
  continuous_invFun := rescale_continuous _

/-- The real sup-norm coordinates used by Mathlib's classical CW complex
carry the open ball, closed ball and sphere onto the corresponding product loci. -/
def cubeCoordinates (i j : ℕ) : (Fin (2*(i+j)) → ℝ) ≃ₜ (V i × V j) :=
  radialAmbientEquiv ((EuclideanSpace.equiv _ ℝ).symm.trans (realCoordinates i j).symm)

theorem cubeCoordinates_norm (i j : ℕ) (x : Fin (2*(i+j)) → ℝ) :
    ‖cubeCoordinates i j x‖ = ‖x‖ := rescale_norm _ _

end
end OMA.CellularDisks
