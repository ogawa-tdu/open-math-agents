import HodgeFermatKoppelmanOffWedge

/-! Two normalizations for the mixed coefficient. The displayed Leray row
evaluates to one on the affine displacement. Using 2πi times that vector
for the Koszul contraction divides each of its four factors by 2πi. -/
namespace OMA.FermatFourfold.Pham.KoppelmanOff
open ContinuousAlternatingMap
noncomputable section
set_option maxRecDepth 4096

theorem eta_row_normalized (k : Fin 6) (w z t : Homogeneous) (hw : w k ≠ 0)
    (ht : polarizedGram w z t ≠ 0) :
    applyRow (Hefer.normalization • displacement k w z)
      (Hefer.normalization⁻¹ • lerayRow k w z t) = 1 := by
  have h := lerayRow_normalized k w z t hw ht
  rw [applyRow_eq] at h ⊢
  simp only [Pi.smul_apply, smul_eq_mul]
  trans ∑ i, lerayRow k w z t i * displacement k w z i
  · apply Finset.sum_congr rfl
    intro i _
    field_simp [Hefer.normalization_ne]
  · exact h

theorem mixedWedge_scale (c : ℂ) (h b : Row) (D : Fin 3 → Row) :
    mixedWedgeCoefficient h (c • b) (fun i => c • D i) = c^4 * mixedWedgeCoefficient h b D := by
  simp only [mixedWedgeCoefficient_eq, numerator]
  change -6 * determinant (Fin.cons h (Fin.cons (c • b) (fun i => c • D i))) =
    c^4 * (-6 * determinant (Fin.cons h (Fin.cons b D)))
  let m := determinant.curryLeft h
  have hrows : (Fin.cons (c • b) (fun i => c • D i) : Fin 4 → Row) =
      fun i => c • (Fin.cons b D : Fin 4 → Row) i := by
    funext i
    induction i using Fin.cases <;> simp
  change -6 * m (Fin.cons (c • b) (fun i => c • D i)) = c^4 * (-6 * m (Fin.cons b D))
  rw [hrows, m.map_smul_univ]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring

/-- Numerical conversion in four coordinates, with the four factors of
2i from the complex-to-real volume and the source-first wedge convention. -/
theorem flat_normalization_constant :
    (2 * Complex.I)^4 * (-6 * Hefer.normalization⁻¹^4) = -6 / (Real.pi : ℂ)^4 := by
  unfold Hefer.normalization
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hπ,Complex.I_ne_zero]

end
end OMA.FermatFourfold.Pham.KoppelmanOff
