import HodgeFermatResidueCoveringLines
import HodgeFermatResidueNegativeDegree

/-! Holomorphic coefficients of negative homogeneous degree vanish on the
punctured Fermat cone. It suffices to test holomorphicity on rational lines. -/
namespace OMA.FermatFourfold.Pham.CanonicalVanishing
noncomputable section
private abbrev Six := Fin 6 → ℂ

theorem negative_coefficient_vanishes (k : ℕ) (f : Six → ℂ)
    (homogeneous : ∀ y : Six, y ≠ 0 → (∑ i, y i ^ 3) = 0 → ∀ t : ℂ, t ≠ 0 →
      f (t • y) = (t⁻¹)^(k+1) * f y)
    (holomorphic : ∀ z w : Six, (∀ a b : ℂ, a • z + b • w = 0 → a = 0 ∧ b = 0) →
      (∀ a b : ℂ, (∑ i, (a*z i+b*w i)^3) = 0) →
      Differentiable ℂ (fun t : ℂ => f (z + t • w)))
    {z : Six} (hz : z ≠ 0) (hF : ∑ i, z i^3 = 0) : f z = 0 := by
  obtain ⟨w,hi,hm⟩ := exists_line hz hF
  have hf := holomorphic z w hi hm
  have hg := holomorphic w z (fun a b he => by
    have h := hi b a ((add_comm (b • z) (a • w)).trans he)
    exact ⟨h.2,h.1⟩) (fun a b => by simpa only [add_comm] using hm b a)
  have ht (t : ℂ) (hn : t ≠ 0) :
      f (z + t • w) = (t⁻¹)^(k+1) * f (w + t⁻¹ • z) := by
    have hy : w + t⁻¹ • z ≠ 0 := by
      intro he
      exact one_ne_zero (hi t⁻¹ 1 (by simpa only [one_smul,add_comm] using he)).2
    have hFy : (∑ i, ((w + t⁻¹ • z) i)^3) = 0 := by
      simpa only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,one_mul,add_comm] using hm t⁻¹ 1
    have he : t • (w + t⁻¹ • z) = z + t • w := by
      rw [smul_add,smul_smul,mul_inv_cancel₀ hn,one_smul,add_comm]
    simpa only [he] using homogeneous _ hy hFy _ hn
  have h := negative_degree_on_line k hf (hg.continuous.continuousAt) ht 0
  simpa only [zero_smul,add_zero] using h

end
end OMA.FermatFourfold.Pham.CanonicalVanishing
