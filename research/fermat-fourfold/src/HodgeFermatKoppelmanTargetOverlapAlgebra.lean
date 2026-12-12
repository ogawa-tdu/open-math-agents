import HodgeFermatKoppelmanSingularity

/-! Target gauge invariance of the polarized mixed kernel. Changes of
homogeneous lift add a multiple of the radial covector to each tangent row. -/
namespace OMA.FermatFourfold.Pham.KoppelmanOff
noncomputable section
set_option maxRecDepth 4096

theorem weightedHefer_target_scale (w z : Homogeneous) (c : ℂ) :
    Hefer.Projective.weightedHefer w (c • z) = c^4 • Hefer.Projective.weightedHefer w z := by
  ext v
  have h (i : Fin 6) :
      Hefer.numerator (Hefer.Projective.alpha w (c • z) • w) (c • z) i =
        c^2 * Hefer.numerator (Hefer.Projective.alpha w z • w) z i := by
    simp only [Hefer.numerator, map_smul, Pi.smul_apply, smul_eq_mul]
    ring
  simp only [Hefer.Projective.weightedHefer, _root_.smul_apply, smul_eq_mul,
    Hefer.Projective.heferOne_apply, h, mul_assoc, ← Finset.mul_sum]
  rw [map_smul]
  simp only [smul_eq_mul]
  ring

theorem polarizedGram_target_scale (w z t : Homogeneous) (α β : ℂ) :
    polarizedGram w (α • z) (β • t) = (α*β) * polarizedGram w z t := by
  have hleft (f g : Homogeneous) (c : ℂ) : dot (c • f) g = c * dot f g := by
    simp only [dot, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]
  have hright (f g : Homogeneous) (c : ℂ) : dot f (c • g) = c * dot f g := by
    simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm]
  simp only [polarizedGram_eq, hleft, hright]
  ring

/-- The determinant expression also represents Lean's totalized kernel
at a zero denominator, where the undifferentiated Leray row vanishes. -/
theorem polarizedKernel_cancel_all (k : Fin 6) (w z t : Homogeneous) (u : Fin 3 → Homogeneous) :
    polarizedKernel k w z t u =
      determinant (Fin.cons (affineRow k (Hefer.Projective.weightedHefer w z))
        (Fin.cons (affineNumerator k w t) (fun i => affineNumerator k w (u i)))) /
          (polarizedGram w z t)^4 := by
  by_cases h : polarizedGram w z t = 0
  · have hz : lerayRow k w z t = 0 := by ext j; simp [lerayRow,h]
    change numerator _ (lerayRow k w z t) _ = _
    simp [hz,h]
  · exact polarizedKernel_cancel k w z t h u

/-- The holomorphic target lift has weight four in the Hefer row. The
four Leray rows give the same power of the conjugate lift as the Gram
denominator. The radial derivative of the choice of lift cancels exactly. -/
theorem polarizedKernel_target_overlap (k : Fin 6) (w z t : Homogeneous)
    {α β : ℂ} (ha : α ≠ 0) (hb : β ≠ 0) (u : Fin 3 → Homogeneous) (q : Fin 3 → ℂ) :
    polarizedKernel k w (α • z) (β • t) (fun i => β • u i + q i • t) =
      polarizedKernel k w z t u := by
  have hrow : affineRow k (Hefer.Projective.weightedHefer w (α • z)) =
      α^4 • affineRow k (Hefer.Projective.weightedHefer w z) := by
    rw [weightedHefer_target_scale]
    rfl
  have hfirst (h : Row) (R : Fin 4 → Row) (s : ℂ) :
      determinant (Fin.cons (s • h) R) = s * determinant (Fin.cons h R) := by
    change (determinant.curryLeft (s • h)) R = s * (determinant.curryLeft h) R
    rw [map_smul]
    rfl
  simp only [polarizedKernel_cancel_all, hrow, map_smul, map_add, polarizedGram_target_scale,
    hfirst, determinant_cancel, mul_pow]
  field_simp

end
end OMA.FermatFourfold.Pham.KoppelmanOff
