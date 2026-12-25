import HSPChangeIntegral
import HSPChangeGram
noncomputable section
namespace OMA.HodgeKodaira.Pairing
open OMA.S_wp_hodge_conjecture OMA.FS OMA.FS.Projector OMA.HodgeLefschetz OMA.HodgeFiniteness
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace ContDiff
variable {n d : ℕ} {Y : Set (HSpace n)} {L B : HolLine Y d} {p : Finset (Patch L)}
variable (P : WeightedCover p) (C : ∀ i : ↥p, Chart i.val) (i j : ↥p)

variable (F : Frames L B) (M : HermMetric B) (t s : SmoothSec B)
variable {S : Set (HChartSpace d)}

theorem embed_change (hc : IsCompact S) (ha : S ⊆ Active P i)
    (hz : ∀ j : ↥p, ∀ y ∈ j.val.K, j.val.point y ∉ i.val.point '' S →
      t.val (F.idx j.val) (j.val.point y) = 0) :
    ⟪embedL2 P F M t,embedL2 P F M s⟫_ℂ = ∫ u in S, (vol P C i u : ℂ) *
      (M.weight (F.idx i.val) (i.val.point u) : ℂ) * s.val (F.idx i.val) (i.val.point u) *
        star (t.val (F.idx i.val) (i.val.point u)) := by
  have h (j : ↥p) := change_component P C i j hc ha
    (scalarTerm j F M t s) (scalarTerm i F M t s) (scalar_cont j F M t s)
    (by
      intro y hy hy'
      rw [scalarTerm,hz j y hy hy',star_zero,mul_zero])
    (fun _ _ h => scalar_transfer C i j F M t s h)
  change ⟪samples P F M t,samples P F M s⟫_ℂ = _
  rw [PiLp.inner_apply]
  trans ∑ j : ↥p, ∫ u in S, (ratio P C i j u : ℂ) * scalarTerm i F M t s u
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [← (h j).2]
    simp only [samples,PiLp.toLp_apply]
    rw [pack_inner]
    refine setIntegral_congr_fun j.val.compact.measurableSet fun u hu => ?_
    rw [factor_inner P F M j hu,cutWeight,Set.indicator_of_mem hu,scalarTerm]
    simp only [mul_assoc]
  · rw [← integral_finsetSum _ (fun j _ => (h j).1)]
    refine setIntegral_congr_fun hc.measurableSet fun u _ => ?_
    simp only [← Finset.sum_mul,vol,Complex.ofReal_sum,scalarTerm,mul_assoc]

theorem db_change (hs : SmoothProj n d Y) (hc : IsCompact S) (ha : S ⊆ Active P i)
    (hz : ∀ j : ↥p, ∀ y ∈ j.val.K, j.val.point y ∉ i.val.point '' S →
      ∀ k, t.secDb (F.idx j.val) j.val.g y k = 0) :
    ⟪dbL2 P F M t,dbL2 P F M s⟫_ℂ = ∫ u in S,
      ∑ r : Fin d, (∑ l, gram P C i u r l * s.secDb (F.idx i.val) i.val.g u l) *
        (M.weight (F.idx i.val) (i.val.point u) : ℂ) *
          star (t.secDb (F.idx i.val) i.val.g u r) := by
  have h (j : ↥p) (k : Fin d) := change_component P C i j hc ha
    (dbTerm j F M t s k) (pullDb C i j F M t s k) (db_cont j F M t s k)
    (by
      intro y hy hy'
      rw [dbTerm,hz j y hy hy' k,star_zero,mul_zero])
    (fun _ hu h => db_transfer P C i j F M t s hs (ha hu) h k)
  change ⟪differentials P F M t,differentials P F M s⟫_ℂ = _
  rw [PiLp.inner_apply]
  trans ∑ j : ↥p, ∫ u in S, ∑ k : Fin d, (ratio P C i j u : ℂ) * pullDb C i j F M t s k u
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [PiLp.inner_apply,integral_finsetSum _ (fun k _ => (h j k).1)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [component_pair,← (h j k).2]
    refine setIntegral_congr_fun j.val.compact.measurableSet fun u hu => ?_
    rw [flux,cutWeight,Set.indicator_of_mem hu,dbTerm]
    simp only [mul_assoc]
  · rw [← integral_finsetSum _ (fun j _ =>
      integrable_finsetSum _ (fun k _ => (h j k).1))]
    exact setIntegral_congr_fun hc.measurableSet fun u _ => sum_gram P C i F M t s u

end OMA.HodgeKodaira.Pairing
