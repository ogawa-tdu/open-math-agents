import HSPCoverRegion
import HSPRegular
noncomputable section
namespace OMA.HodgeKodaira.Pairing
open OMA.S_wp_hodge_conjecture OMA.FS OMA.FS.Projector OMA.HodgeLefschetz OMA.HodgeFiniteness
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace ContDiff
variable {n d : ℕ} {Y : Set (HSpace n)} {L B : HolLine Y d} {p : Finset (Patch L)}
variable (P : WeightedCover p) (C : ∀ i : ↥p, Chart i.val) (i j : ↥p)
open LocalEnergy
variable (S : ↥p → Set (HChartSpace d))

def rowCost (k : Fin d) (x : HChartSpace d) :=
  ratio P C i j x * ∑ l, ‖star (back C i j x k l)‖^2

variable (hc : ∀ i, IsCompact (S i)) (ha : ∀ i, S i ⊆ Active P i)

include hc ha in
theorem row_bdd (k : Fin d) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x ∈ region P i j S, rowCost P C i j k x ≤ A := by
  have h : ContinuousOn (rowCost P C i j k) (region P i j S) := by
    intro x hx
    have e := back_cont P C i j (ha i hx.1) (region_domain P i j S ha hx) k
    apply ContinuousAt.continuousWithinAt
    have hsum : ContinuousAt (fun y => ∑ l, ‖star (back C i j y k l)‖^2) x := by
      unfold ContinuousAt
      apply tendsto_finsetSum
      intro l _
      exact ((continuous_apply l).continuousAt.comp e).star.norm.pow 2
    exact (ratio_cont P C i j (ha i hx.1)).mul hsum
  obtain ⟨A,hA⟩ := (region_compact P i j S hc ha).exists_bound_of_continuousOn h
  exact ⟨max 0 A,le_max_left _ _,fun x hx =>
    (le_abs_self _).trans ((hA x hx).trans (le_max_right _ _))⟩

variable (F : Frames L B) (M : HermMetric B) (s : SmoothSec B)

def weightedCost (k : Fin d) (x : HChartSpace d) :=
  P.ρ i (i.val.point x) * cost i.val M (F.idx i.val) s k x

theorem weighted_int (k : Fin d) : IntegrableOn (weightedCost P i F M s k) i.val.K := by
  have c := ((P.smooth i 0).continuous.comp_continuousOn i.val.continuous).mono i.val.sub
  exact (c.mul (((F.weight_cont M i.val).mul
    (Complex.continuous_normSq.comp_continuousOn (F.db_cont s i.val k))).mono i.val.sub)
    ).integrableOn_compact i.val.compact

theorem cost_nn (k : Fin d) {x} (hx : x ∈ i.val.K) :
    0 ≤ cost i.val M (F.idx i.val) s k x :=
  mul_nonneg (M.pos _ _ (i.val.belongs (i.val.sub hx)) (F.mem _ _ (i.val.sub hx))).le
    (Complex.normSq_nonneg _)

theorem db_real (k : Fin d) (x : HChartSpace d) :
    (dbTerm i F M s s k x).re = cost i.val M (F.idx i.val) s k x := by
  rw [dbTerm,mul_assoc,Complex.star_def,Complex.mul_conj,
    ← Complex.ofReal_mul,Complex.ofReal_re]
  rfl

theorem cost_shift (hs : SmoothProj n d Y) (k : Fin d) (x : HChartSpace d)
    (h : x ∈ Active P i) (ho : x ∈ domain i j) :
    jac C i j x * weightedCost P j F M s k (coord C i j x) ≤
      rowCost P C i j k x * ∑ l, cost i.val M (F.idx i.val) s l x := by
  have hx := i.val.sub (interior_subset h.1)
  have mw := M.pos (F.idx i.val) _ (i.val.belongs hx) (F.mem _ _ hx)
  have hg : 0 ≤ ratio P C i j x := by
    rw [ratio,if_pos ho]
    exact mul_nonneg (abs_nonneg _) (P.nn j _)
  have e : cost j.val M (F.idx j.val) s k (coord C i j x) =
      M.weight (F.idx i.val) (i.val.point x) * ‖transDb C i j F s k x‖^2 := by
    rw [← db_real,db_transfer P C i j F M s s hs h ho k,pullDb,mul_assoc,
      Complex.star_def,Complex.mul_conj,← Complex.ofReal_mul,Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
  have q := row_square (fun l => s.secDb (F.idx i.val) i.val.g x l)
    (fun l => star (back C i j x k l))
  rw [weightedCost,e,(transport_mem C i j ho).2,← mul_assoc,
    ← show ratio P C i j x = jac C i j x * P.ρ j (i.val.point x) by rw [ratio,if_pos ho]]
  unfold rowCost cost
  simp only [Complex.normSq_eq_norm_sq,← Finset.mul_sum]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left q mw.le) hg).trans_eq
  change _ = ratio P C i j x * _ * (M.weight (F.idx i.val) (i.val.point x) * _)
  ring

end OMA.HodgeKodaira.Pairing
