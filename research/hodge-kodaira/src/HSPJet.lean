import HSPBase

/-! In the local test the reciprocal weight cancels the line metric.
The conjugate derivative produces exactly the two lower order terms. -/
noncomputable section
namespace OMA.HodgeKodaira.Pairing
open OMA.S_wp_hodge_conjecture OMA.FS OMA.FS.Projector OMA.HodgeLefschetz
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace ContDiff
variable {n d : ℕ} {Y : Set (HSpace n)} {L B : HolLine Y d} {p : Finset (Patch L)}

variable {φ χ b : HChartSpace d → ℝ}

def probeFn (φ χ b : HChartSpace d → ℝ) (x : HChartSpace d) : ℂ :=
  Complex.exp (φ x) * ((χ x : ℂ) * (b x : ℂ))

theorem probe_test (s : ∀ k : ℕ, ContDiff ℝ k φ)
    (h : ContDiff ℝ ∞ χ) (hb : ContDiff ℝ ∞ b) (hc : HasCompactSupport b) :
    TestFun (probeFn φ χ b) := by
  have cd (k : ℕ) : ContDiff ℝ k (probeFn φ χ b) :=
    (Complex.ofRealCLM.contDiff.comp (s k)).cexp.mul
      ((Complex.ofRealCLM.contDiff.comp (h.of_le (WithTop.coe_le_coe.mpr le_top))).mul
       (Complex.ofRealCLM.contDiff.comp (hb.of_le (WithTop.coe_le_coe.mpr le_top))))
  exact ⟨cd, HasCompactSupport.mul_left
    (HasCompactSupport.mul_left (hc.comp_left (Complex.ofReal_zero)))⟩

theorem probe_cancel (x : HChartSpace d) :
    (Real.exp (-φ x) : ℂ) * star (probeFn φ χ b x) = (χ x : ℂ) * b x := by
  simp only [probeFn,← Complex.ofReal_exp,Complex.star_def,map_mul,Complex.conj_ofReal]
  rw [← mul_assoc,← Complex.ofReal_mul,← Real.exp_add,neg_add_cancel,Real.exp_zero]
  simp

theorem probe_grad (s : ∀ k : ℕ, ContDiff ℝ k φ)
    (h : ContDiff ℝ ∞ χ) (hb : ContDiff ℝ ∞ b) (hc : HasCompactSupport b)
    (j : Fin d) (x : HChartSpace d) :
    (Real.exp (-φ x) : ℂ) * star (db j (probeFn φ χ b) x) =
      (b x : ℂ) * grad χ j x +
        (χ x : ℂ) * (grad b j x + (b x : ℂ) * grad φ j x) := by
  have real : (fun y => star (probeFn φ χ b y)) = probeFn φ χ b := by
    funext y
    simp only [probeFn,← Complex.ofReal_exp,Complex.star_def,map_mul,Complex.conj_ofReal]
  rw [← dz_conj (probe_test s h hb hc),real]
  have df (f : HChartSpace d → ℝ) (e : ContDiff ℝ 1 f) :
      DifferentiableAt ℝ (fun y => (f y : ℂ)) x :=
    (Complex.ofRealCLM.contDiff.comp e).differentiable (by simp) x
  have der := (df φ (s 1)).hasFDerivAt.cexp.mul
    ((df χ (h.of_le (WithTop.coe_le_coe.mpr le_top))).hasFDerivAt.mul (df b (hb.of_le (WithTop.coe_le_coe.mpr le_top))).hasFDerivAt)
  unfold grad dz probeFn
  erw [der.fderiv]
  have cancel : (Real.exp (-φ x) : ℂ) * Complex.exp (φ x) = 1 := by
    rw [← Complex.ofReal_exp,← Complex.ofReal_mul,← Real.exp_add,neg_add_cancel,Real.exp_zero]
    simp
  simp only [add_apply,smul_apply,smul_eq_mul,Pi.mul_apply]
  have e := congrArg (fun z => ((b x : ℂ) * grad χ j x +
      (χ x : ℂ) * (grad b j x + (b x : ℂ) * grad φ j x)) * z) cancel
  simp only [grad,dz] at e
  linear_combination e

end OMA.HodgeKodaira.Pairing
