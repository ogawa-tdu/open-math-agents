import HPLMassLevi
import HPLNormalPL

/-! The complex Hessian identity for a holomorphic section in coordinates
adapted to its transverse divisor. -/
noncomputable section
namespace OMA.HodgeLelong.NormalCoordinates
open OMA.S_wp_hodge_conjecture OMA.HodgeKodaira
open MeasureTheory Set Filter
open scoped ContDiff ComplexConjugate

variable {e n : ℕ} {Y : Set (HSpace n)} {L : HolLine Y (e+1)}
  {s : Section L} {x : HSpace n} (C : NormalCoordinates s x)

theorem lelong_levi (M : HermMetric L) {φ : ℂ × HChartSpace e → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ C.V)
    (u v : ℂ × HChartSpace e) :
    (∫ t, logNorm M s (C.point t) * fourLevi u v φ t) =
      u.1 * conj v.1 * ((2 * Real.pi : ℂ) * (∫ y, φ (0,y))) -
      (1/2 : ℂ) * (∫ t, fourLevi u v (C.potential M) t * φ t) := by
  have hw (t) (ht : t ∈ tsupport φ) : ContDiffAt ℝ 2 (C.potential M) t :=
    C.potential_smooth M (hs ht) 2
  refine Eq.trans ?_ (flat_lelong_levi hφ hc hw u v)
  apply integral_congr_ae
  filter_upwards [away (e := e)] with t ht
  by_cases h : t ∈ tsupport φ
  · have eq : s.val C.P.i (C.point t) = t.1 := C.eqn _ (hs h)
    rw [logNorm_eq M s (C.mem (hs h)) (C.frame (hs h)) (eq.symm ▸ ht),eq]
    rfl
  · rw [fourLevi_zero u v h,mul_zero,mul_zero]

end OMA.HodgeLelong.NormalCoordinates
