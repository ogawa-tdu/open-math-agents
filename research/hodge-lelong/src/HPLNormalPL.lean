import HPLNormal
import HPLMassFlat
import HPLSlice

/-! The metric potential is smooth on the chart and the first coordinate
hyperplane is negligible for ambient volume. -/

noncomputable section
namespace OMA.HodgeLelong
open OMA.S_wp_hodge_conjecture OMA.HodgeKodaira
open Set Filter
open scoped Topology
variable {e : ℕ}

open MeasureTheory OMA.HodgeFiniteness
open scoped ContDiff
variable {n : ℕ} {Y : Set (HSpace n)} {L : HolLine Y (e+1)}
  {s : Section L} {x : HSpace n}

namespace NormalCoordinates

variable (C : NormalCoordinates s x)

def potential (M : HermMetric L) (t : ℂ × HChartSpace e) : ℂ :=
  M.potential C.P.i (C.point t)

theorem potential_smooth (M : HermMetric L) {t} (ht : t ∈ C.V) (k : ℕ) :
    ContDiffAt ℝ k (C.potential M) t := by
  have hq := (holomorphic_smooth C.openV C.diff k).contDiffAt (C.openV.mem_nhds ht)
  exact Complex.ofRealCLM.contDiff.contDiffAt.comp t
    ((M.potential_smooth C.P.i C.P.hg _ (C.maps ht) (C.frame ht) k).comp t hq)

theorem away : ∀ᵐ t : ℂ × HChartSpace e, t.1 ≠ 0 := by
  rw [ae_iff,Measure.volume_eq_prod]
  refine measure_mono_null (t := ({0} : Set ℂ) ×ˢ (univ : Set (HChartSpace e))) ?_ ?_
  · exact fun _ ht => ⟨not_not.mp ht,mem_univ _⟩
  · rw [Measure.prod_prod,measure_singleton,zero_mul]

theorem lap_zero {φ : ℂ × HChartSpace e → ℂ} {t} (ht : t ∉ tsupport φ) :
    normalLap φ t = 0 := by
  have h (u) : directional u (directional u φ) t = 0 :=
    (notMem_tsupport_iff_eventuallyEq.mp
      (show t ∉ tsupport (directional u (directional u φ)) from
        fun hu => ht (directional_support u _ (directional_support u _ hu)))).eq_of_nhds
  rw [normalLap,h,h,add_zero]

theorem logNorm_ae (M : HermMetric L) {φ : ℂ × HChartSpace e → ℂ} (hs : tsupport φ ⊆ C.V) :
    (fun t => logNorm M s (C.point t) * normalLap φ t) =ᵐ[volume]
      (fun t => ((Real.log ‖t.1‖ : ℂ) - (1/2 : ℂ) * C.potential M t) * normalLap φ t) := by
  filter_upwards [away (e := e)] with t ht
  by_cases h : t ∈ tsupport φ
  · have eq : s.val C.P.i (C.point t) = t.1 := C.eqn _ (hs h)
    rw [logNorm_eq M s (C.mem (hs h)) (C.frame (hs h)) (eq.symm ▸ ht),eq]
    rfl
  · rw [lap_zero h,mul_zero,mul_zero]

theorem logNorm_integrable (M : HermMetric L) {φ : ℂ × HChartSpace e → ℂ}
    (hφ : Continuous φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ C.V) :
    Integrable (fun t => logNorm M s (C.point t) * φ t) := by
  let _ := prod_haar (HChartSpace e)
  have hw (t) (ht : t ∈ tsupport φ) : ContinuousAt (C.potential M) t :=
    (C.potential_smooth M (hs ht) 0).continuousAt
  refine ((normal_log_integrable hφ hc).sub
    ((directional_integrable hφ hc hw).const_mul (1/2 : ℂ))).congr ?_
  filter_upwards [away (e := e)] with t ht
  by_cases h : t ∈ tsupport φ
  · have eq : s.val C.P.i (C.point t) = t.1 := C.eqn _ (hs h)
    rw [logNorm_eq M s (C.mem (hs h)) (C.frame (hs h)) (eq.symm ▸ ht),eq,
      sub_mul,mul_assoc]
    rfl
  · have hz : φ t = 0 := (notMem_tsupport_iff_eventuallyEq.mp h).eq_of_nhds
    simp [hz]

theorem lelong (M : HermMetric L) {φ : ℂ × HChartSpace e → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ C.V) :
    (∫ t, logNorm M s (C.point t) * normalLap φ t) =
      (2 * Real.pi : ℂ) * (∫ y, φ (0,y)) -
      (1/2 : ℂ) * (∫ t, normalLap (C.potential M) t * φ t) := by
  refine (integral_congr_ae (C.logNorm_ae M hs)).trans ?_
  exact flat_lelong hφ hc (fun t ht => C.potential_smooth M (hs ht) 2)

theorem lelong_tangent (M : HermMetric L) {φ : ℂ × HChartSpace e → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ C.V)
    (v : HChartSpace e) (u : ℂ × HChartSpace e) :
    (∫ t, logNorm M s (C.point t) * directional (0,v) (directional u φ) t) =
      -(1/2 : ℂ) * (∫ t, directional u (directional (0,v) (C.potential M)) t * φ t) := by
  have hw (t) (ht : t ∈ tsupport φ) : ContDiffAt ℝ 2 (C.potential M) t :=
    C.potential_smooth M (hs ht) 2
  refine Eq.trans ?_ (flat_lelong_tangent hφ hc hw v u)
  apply integral_congr_ae
  filter_upwards [away (e := e)] with t ht
  by_cases h : t ∈ tsupport φ
  · have eq : s.val C.P.i (C.point t) = t.1 := C.eqn _ (hs h)
    rw [logNorm_eq M s (C.mem (hs h)) (C.frame (hs h)) (eq.symm ▸ ht),eq]
    rfl
  · have hz : directional (0,v) (directional u φ) t = 0 :=
      (notMem_tsupport_iff_eventuallyEq.mp
        (show t ∉ tsupport (directional (0,v) (directional u φ)) from
          fun hu => h (directional_support u _ (directional_support (0,v) _ hu)))).eq_of_nhds
    rw [hz,mul_zero,mul_zero]

end NormalCoordinates
end OMA.HodgeLelong
