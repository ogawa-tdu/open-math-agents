import HPLMassDeriv
import HPLMassRadial
import HPLUnit

/-! Transfer the two derivatives from a compact test to the smoothed logarithm. -/
noncomputable section
namespace OMA.HodgeLelong
open MeasureTheory Filter Set Metric Complex
open scoped Topology ContDiff


private theorem cast_d {g : ℂ → ℝ} (hg : Differentiable ℝ g) (v z : ℂ) :
    fderiv ℝ (fun x => (g x : ℂ)) z v = (fderiv ℝ g z v : ℂ) := by
  change fderiv ℝ (Complex.ofRealCLM ∘ g) z v = _
  rw [fderiv_comp z Complex.ofRealCLM.differentiableAt (hg z), Complex.ofRealCLM.fderiv]
  rfl

private theorem cast_dd {g : ℂ → ℝ} (hg : ContDiff ℝ ∞ g) (v z : ℂ) :
    second (fun x => (g x : ℂ)) v z =
      (fderiv ℝ (fun x => fderiv ℝ g x v) z v : ℂ) := by
  have hd : ContDiff ℝ ∞ (fun x => fderiv ℝ g x v) :=
    (hg.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  simp only [second,cast_d (hg.differentiable (by simp)),cast_d (hd.differentiable (by simp))]

theorem lap_softLog {t : ℝ} (ht : 0 < t) (z : ℂ) :
    lap (fun x => (softLog t x : ℂ)) z = (regularMass t z : ℂ) := by
  rw [lap,cast_dd (softLog_smooth ht),cast_dd (softLog_smooth ht),
    ← Complex.ofReal_add,softLog_trace ht]
  rfl

theorem softLog_by_parts {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    {t : ℝ} (ht : 0 < t) :
    (∫ z : ℂ, (softLog t z : ℂ) * lap f z) = ∫ z : ℂ, (regularMass t z : ℂ) * f z := by
  have sm : ContDiff ℝ 2 (fun x => (softLog t x : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp ((softLog_smooth ht).of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)))
  rw [lap_parts (g := fun x => (softLog t x : ℂ)) hf hc (fun _ _ => sm.contDiffAt)]
  simp only [lap_softLog ht]


end OMA.HodgeLelong
