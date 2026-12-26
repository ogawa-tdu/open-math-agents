import HPLMassMoment

/-! Wirtinger normalization.  With constant complex directions, the expression
below is four times the complex Hessian, linear in u and conjugate-linear in v. -/
noncomputable section
namespace OMA.HodgeLelong
open MeasureTheory Filter Set Metric Complex
open scoped Topology ContDiff

open scoped ComplexConjugate
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {φ w : ℂ × E → ℂ}

def fourLevi (u v : ℂ × E) (φ : ℂ × E → ℂ) (x : ℂ × E) : ℂ :=
  directional u (directional v φ) x +
  directional (I • u) (directional (I • v) φ) x +
  I * (directional u (directional (I • v) φ) x -
      directional (I • u) (directional v φ) x)

theorem fourLevi_zero (u v : ℂ × E) {x : ℂ × E} (hx : x ∉ tsupport φ) :
    fourLevi u v φ x = 0 := by
  have h (a b : ℂ × E) : directional a (directional b φ) x = 0 :=
    (notMem_tsupport_iff_eventuallyEq.mp
      (show x ∉ tsupport (directional a (directional b φ)) from
        fun he => hx (directional_support b _ (directional_support a _ he)))).eq_of_nhds
  simp [fourLevi,h]

variable [FiniteDimensional ℂ E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)]

theorem logHess_complex (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (u v : ℂ × E) :
    logHess φ u v + logHess φ (I • u) (I • v) +
      I * (logHess φ u (I • v) - logHess φ (I • u) v) =
    u.1 * conj v.1 * ((2 * Real.pi : ℂ) * (∫ y : E, φ (0,y))) := by
  have d (a b : ℂ × E) : logHess φ a b =
      (a.1.re : ℂ) * ((b.1.re : ℂ) * logHess φ (1,0) (1,0) +
        (b.1.im : ℂ) * logHess φ (I,0) (1,0)) +
      (a.1.im : ℂ) * ((b.1.re : ℂ) * logHess φ (I,0) (1,0) +
        (b.1.im : ℂ) * logHess φ (I,0) (I,0)) := by
    rw [logHess_decompose hφ hc a b,logHess_comm hφ (1,0) b,logHess_comm hφ (I,0) b,
      logHess_decompose hφ hc b (1,0),logHess_decompose hφ hc b (I,0),
      logHess_comm hφ (1,0) (I,0)]
  rw [d u v,d (I • u) (I • v),d u (I • v),d (I • u) v,← logHess_trace hφ hc]
  simp only [Prod.smul_fst,smul_eq_mul,I_mul_re,I_mul_im,ofReal_neg]
  have e : u.1 * conj v.1 =
      ((u.1.re : ℂ) + (u.1.im : ℂ)*I) * ((v.1.re : ℂ) - (v.1.im : ℂ)*I) := by
    rw [Complex.re_add_im]
    congr 1
    apply Complex.ext <;> simp
  rw [e]
  ring_nf
  simp only [I_sq]
  ring

omit [FiniteDimensional ℂ E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)] in
theorem integral_fourLevi {μ : Measure (ℂ × E)} {g : ℂ × E → ℂ}
    (h : ∀ u v, Integrable (fun x => g x * directional u (directional v φ) x) μ)
    (u v : ℂ × E) :
    (∫ x, g x * fourLevi u v φ x ∂μ) =
      (∫ x, g x * directional u (directional v φ) x ∂μ) +
      (∫ x, g x * directional (I • u) (directional (I • v) φ) x ∂μ) +
      I * ((∫ x, g x * directional u (directional (I • v) φ) x ∂μ) -
           (∫ x, g x * directional (I • u) (directional v φ) x ∂μ)) := by
  have h₁ := h u v
  have h₂ := h (I • u) (I • v)
  have h₃ := h u (I • v)
  have h₄ := h (I • u) v
  simp only [fourLevi,mul_add,mul_left_comm (g _) I,mul_sub (g _)]
  erw [integral_add (h₁.add h₂) ((h₃.sub h₄).const_mul I)]
  simp only [Pi.add_apply,Pi.sub_apply]
  rw [integral_add h₁ h₂,integral_const_mul,integral_sub h₃ h₄]


end OMA.HodgeLelong
