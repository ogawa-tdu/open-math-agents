import HPLMassAway
import HPLMassIntrinsic

/-! Off the support the only contribution is curvature. On overlaps that
term is intrinsic, even when the test meets the divisor. -/
noncomputable section
namespace OMA.HodgeLelong
open OMA.S_wp_hodge_conjecture OMA.HodgeLefschetz OMA.HodgeKodaira OMA.HodgePD
open OMA.HodgeFiniteness OMA.HodgeRank OMA.HodgeBlocks OMA.HodgeFourReduction OMA.HodgeFourCycles
open OMA.HodgeCut OMA.FS OMA.FS.Projector OMA.HodgeWeak OMA.HodgeStrict OMA.HodgeLocal
open OMA.PeriodReduction
open Set Filter
open scoped Topology
variable {n d : ℕ} {Y : Set (HSpace n)} {L : HolLine Y d} {a b : Co n 2}

open MeasureTheory
open scoped ContDiff
variable {e : ℕ} {U : Set (HChartSpace d)} {g : HChartSpace d → Fin (n+1) → ℂ}
  {V : Set (ℂ × HChartSpace e)} {q : ℂ × HChartSpace e → HChartSpace d}
  (hg : HolLiftInto Y U g) (ho : IsOpen V) (dq : DifferentiableOn ℂ q V) (mq : MapsTo q V U)
  (M : HermMetric L) {i j : L.ι} (hi : ∀ t ∈ V, projPt (g (q t)) ∈ L.U i)
  {φ : ℂ × HChartSpace e → ℂ}

def weightChart (M : HermMetric L) (i : L.ι) (g : HChartSpace d → Fin (n+1) → ℂ)
    (q : ℂ × HChartSpace e → HChartSpace d) (t : ℂ × HChartSpace e) : ℂ :=
  M.potential i (projPt (g (q t)))

include hg ho dq mq hi in
theorem weightChart_smooth {t} (ht : t ∈ V) :
    ContDiffAt ℝ 2 (weightChart M i g q) t := by
  have hq := (holomorphic_smooth ho dq 2).contDiffAt (ho.mem_nhds ht)
  exact Complex.ofRealCLM.contDiff.contDiffAt.comp t
    ((M.potential_smooth i hg _ (mq ht) (hi _ ht) 2).comp t hq)

include hg ho dq mq hi in
theorem section_away (s : Section L) (hs : tsupport φ ⊆ V)
    (hn : ∀ t ∈ tsupport φ, projPt (g (q t)) ∉ s.zeros)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (u v : ℂ × HChartSpace e) :
    (∫ t, logNorm M s (projPt (g (q t))) * fourLevi u v φ t) =
      -(1/2:ℂ) * (∫ t, fourLevi u v (weightChart M i g q) t * φ t) := by
  let f := fun t => s.val i (projPt (g (q t)))
  have df : DifferentiableOn ℂ f V := fun t ht =>
    (s.hol i hg _ (mq ht) (hi t ht)).comp_differentiableWithinAt t (dq t ht)
  have ne (t) (ht : t ∈ tsupport φ) : f t ≠ 0 :=
    mt (s.zeros_iff (hg.2.2 _ (mq (hs ht))).2 (hi t (hs ht))).mpr (hn t ht)
  refine Eq.trans ?_ (lelong_away ho df ne hs hφ hc
    (fun _ h => weightChart_smooth hg ho dq mq M hi (hs h)) u v)
  apply integral_congr_ae
  filter_upwards with t
  by_cases ht : t ∈ tsupport φ
  · rw [logNorm_eq M s (hg.2.2 _ (mq (hs ht))).2 (hi t (hs ht)) (ne t ht)]
    rfl
  · simp [fourLevi_zero u v ht]

include hg ho dq mq hi in
theorem curvature_overlap (hj : ∀ t ∈ V, projPt (g (q t)) ∈ L.U j)
    (hs : tsupport φ ⊆ V) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (u v : ℂ × HChartSpace e) :
    (∫ t, fourLevi u v (weightChart M i g q) t * φ t) =
      (∫ t, fourLevi u v (weightChart M j g q) t * φ t) := by
  let f := fun t => L.t i j (projPt (g (q t)))
  have df : DifferentiableOn ℂ f V := fun t ht =>
    (L.hol i j hg _ (mq ht) ⟨hi t ht,hj t ht⟩).comp_differentiableWithinAt t (dq t ht)
  have ne (t) (ht : t ∈ tsupport φ) : f t ≠ 0 :=
    L.ne i j _ (hg.2.2 _ (mq (hs ht))).2 (hi _ (hs ht)) (hj _ (hs ht))
  apply mul_left_cancel₀ (show -(1/2:ℂ) ≠ 0 by norm_num)
  rw [← lelong_away ho df ne hs hφ hc
    (fun _ h => weightChart_smooth hg ho dq mq M hi (hs h)) u v,
    ← lelong_away (g := fun _ => 1) ho (differentiableOn_const _) (fun _ _ => one_ne_zero)
      hs hφ hc (fun _ h => weightChart_smooth hg ho dq mq M hj (hs h)) u v]
  apply integral_congr_ae
  filter_upwards with t
  by_cases ht : t ∈ tsupport φ
  · have change := M.potential_change i j _ (hg.2.2 _ (mq (hs ht))).2
      (hi _ (hs ht)) (hj _ (hs ht))
    simp only [weightChart,f,change,Complex.normSq_eq_norm_sq,Real.log_pow,norm_one,
      Real.log_one,Complex.ofReal_zero]
    push_cast
    ring
  · simp [fourLevi_zero u v ht]


end OMA.HodgeLelong
