import HodgeFourfold

/-! The official simplex integration convention with arbitrary ambient vector space. -/
namespace OMA.SmoothStokes
open OMA.S_wp_hodge_conjecture MeasureTheory
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}

def simplexIntegral (ω : AmbientForm E k) (σ : Simplex k E) : ℂ :=
  ∫ t in OMA.S_wp_hodge_conjecture.stdSimplex k, ω (simplexExtension σ t)
    (fun i => fderiv ℝ (simplexExtension σ) t (Pi.single i 1))

def chainIntegral (ω : AmbientForm E k) (b : Chain k E) : ℂ :=
  b.sum fun σ q => (q : ℂ) * simplexIntegral ω σ

def chainIntegralLinear (ω : AmbientForm E k) : Chain k E →ₗ[ℚ] ℂ :=
  Finsupp.linearCombination ℚ (simplexIntegral ω)

theorem chainIntegralLinear_apply (ω : AmbientForm E k) (b : Chain k E) :
    chainIntegralLinear ω b = chainIntegral ω b := by
  simp only [chainIntegralLinear,Finsupp.linearCombination_apply,Rat.smul_def,chainIntegral]

theorem chainIntegral_eq_period {n : ℕ} (ω : AmbientForm (HSpace n) k) (b : Chain k (HSpace n)) :
    chainIntegral ω b = period ω b := rfl

end
end OMA.SmoothStokes
