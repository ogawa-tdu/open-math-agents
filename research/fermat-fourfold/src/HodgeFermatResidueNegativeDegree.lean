import Mathlib.Analysis.Complex.Liouville

/-! Negative projective degree on the two charts of a rational line.
This is the analytic vanishing used for the cubic fourfold's canonical
degree 3 − 6 = −3. -/
namespace OMA.FermatFourfold.Pham.CanonicalVanishing
open Filter Set
open scoped Topology
noncomputable section

theorem negative_degree_on_line (k : ℕ) {f g : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hg : ContinuousAt g 0)
    (transition : ∀ t : ℂ, t ≠ 0 → f t = (t⁻¹)^(k+1) * g t⁻¹) :
    ∀ t, f t = 0 := by
  have hi : Tendsto (Inv.inv : ℂ → ℂ) (cocompact ℂ) (𝓝 0) := by
    rw [← Metric.cobounded_eq_cocompact]
    exact tendsto_inv₀_cobounded
  have hl := (hi.pow (k+1)).mul (hg.tendsto.comp hi)
  have hs : ({0} : Set ℂ)ᶜ ∈ cocompact ℂ := isCompact_singleton.compl_mem_cocompact
  have he : f =ᶠ[cocompact ℂ] (fun t => (t⁻¹)^(k+1) * g t⁻¹) :=
    mem_of_superset hs (fun t ht => transition t ht)
  intro t
  apply hf.apply_eq_of_tendsto_cocompact
  apply (tendsto_congr' he).mpr
  simpa only [Function.comp_apply,zero_pow (Nat.succ_ne_zero k),zero_mul] using hl

end
end OMA.FermatFourfold.Pham.CanonicalVanishing
