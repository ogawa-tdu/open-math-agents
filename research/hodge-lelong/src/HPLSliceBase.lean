import HPLOrder
import HKMetric
import HKMetricPartition

/-! Restrict a holomorphic section and a Hermitian metric to a germ
of a holomorphic curve through an official projective lift. -/
noncomputable section
namespace OMA.HodgeLelong
open MeasureTheory Filter Set Metric InnerProductSpace
open Complex (I)
open scoped Topology ContDiff
open OMA.S_wp_hodge_conjecture OMA.HodgeKodaira OMA.HodgeLefschetz
variable {n d : ℕ} {Y : Set (HSpace n)} {L : HolLine Y d}

/-- The curve need not be immersed. -/
structure Slice {n : ℕ} (Y : Set (HSpace n)) (d : ℕ) where
  U : Set (HChartSpace d)
  g : HChartSpace d → Fin (n+1) → ℂ
  hg : HolLiftInto Y U g
  a : ℂ → HChartSpace d
  ha : AnalyticAt ℂ a 0
  hu : a 0 ∈ U

namespace Slice
variable (C : Slice Y d) {i j : L.ι}

def pt (z : ℂ) := projPt (C.g (C.a z))

def equation (s : Section L) (i : L.ι) (z : ℂ) := s.val i (C.pt z)

def potential (M : HermMetric L) (i : L.ι) (z : ℂ) : ℂ :=
  M.potential i (C.pt z)

theorem mem : C.pt 0 ∈ Y := (C.hg.2.2 _ C.hu).2

theorem near {S : Set (HSpace n)} (op : IsOpen (Subtype.val ⁻¹' S : Set Y))
    (h : C.pt 0 ∈ S) : ∀ᶠ z : ℂ in 𝓝 0, C.a z ∈ C.U ∧ C.pt z ∈ S :=
  C.ha.continuousAt.eventually (lift_near op C.hg C.hu h)

theorem analytic {S : Set (HSpace n)} {f : HSpace n → ℂ}
    (op : IsOpen (Subtype.val ⁻¹' S : Set Y)) (hf : HolOn Y d S f)
    (h : C.pt 0 ∈ S) : AnalyticAt ℂ (fun z => f (C.pt z)) 0 := by
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  filter_upwards [C.near op h,C.ha.eventually_analyticAt] with z hz ha
  exact (hf C.hg _ hz.1 hz.2).comp z ha.differentiableAt

theorem equation_analytic (s : Section L) (hi : C.pt 0 ∈ L.U i) :
    AnalyticAt ℂ (C.equation s i) 0 :=
  C.analytic (L.opened i) (s.hol i) hi

theorem transition_analytic (hi : C.pt 0 ∈ L.U i) (hj : C.pt 0 ∈ L.U j) :
    AnalyticAt ℂ (fun z => L.t i j (C.pt z)) 0 :=
  C.analytic (S := L.U i ∩ L.U j) ((L.opened i).inter (L.opened j)) (L.hol i j) ⟨hi,hj⟩

theorem order_eq (s : Section L) (hi : C.pt 0 ∈ L.U i) (hj : C.pt 0 ∈ L.U j) :
    analyticOrderAt (C.equation s i) 0 = analyticOrderAt (C.equation s j) 0 := by
  let t := fun z => L.t i j (C.pt z)
  have he : C.equation s i =ᶠ[𝓝 0] t * C.equation s j := by
    filter_upwards [C.near (L.opened i) hi,C.near (L.opened j) hj] with z hz hz'
    exact s.glue i j _ (C.hg.2.2 _ hz.1).2 hz.2 hz'.2
  have ht : AnalyticAt ℂ t 0 := C.transition_analytic hi hj
  rw [analyticOrderAt_congr he,analyticOrderAt_mul ht (C.equation_analytic s hj),
    ht.analyticOrderAt_eq_zero.mpr (L.ne i j _ C.mem hi hj),zero_add]

theorem potential_smooth (M : HermMetric L) (hi : C.pt 0 ∈ L.U i) :
    ∀ᶠ z : ℂ in 𝓝 0, ContDiffAt ℝ 2 (C.potential M i) z := by
  filter_upwards [C.near (L.opened i) hi,C.ha.eventually_analyticAt] with z hz ha
  have h : ContDiffAt ℝ 2 C.a z := ha.contDiffAt.restrict_scalars ℝ
  exact Complex.ofRealCLM.contDiff.contDiffAt.comp z
    ((M.potential_smooth i C.hg _ hz.1 hz.2 2).comp z h)

end Slice
end OMA.HodgeLelong
