import HSPChangeFrame
noncomputable section
namespace OMA.HodgeKodaira.Pairing
open OMA.S_wp_hodge_conjecture OMA.FS OMA.FS.Projector OMA.HodgeLefschetz OMA.HodgeFiniteness
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace ContDiff
variable {n d : ℕ} {Y : Set (HSpace n)} {L B : HolLine Y d} {p : Finset (Patch L)}
variable (P : WeightedCover p) (C : ∀ i : ↥p, Chart i.val) (i j : ↥p)

variable (F : Frames L B) (M : HermMetric B) (t s : SmoothSec B)

theorem sum_gram (u : HChartSpace d) :
    (∑ j : ↥p, ∑ k, (ratio P C i j u : ℂ) * pullDb C i j F M t s k u) =
      ∑ r : Fin d, (∑ l, gram P C i u r l * s.secDb (F.idx i.val) i.val.g u l) *
        (M.weight (F.idx i.val) (i.val.point u) : ℂ) *
          star (t.secDb (F.idx i.val) i.val.g u r) := by
  let R (j : ↥p) (k r l : Fin d) :=
    (ratio P C i j u : ℂ) * (back C i j u k r * star (back C i j u k l)) *
      s.secDb (F.idx i.val) i.val.g u l * (M.weight (F.idx i.val) (i.val.point u) : ℂ) *
        star (t.secDb (F.idx i.val) i.val.g u r)
  have h (j : ↥p) (k : Fin d) :
      (ratio P C i j u : ℂ) * pullDb C i j F M t s k u = ∑ r, ∑ l, R j k r l := by
    unfold pullDb
    rw [transDb,transDb,star_sum,Finset.mul_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [star_mul,star_star,Finset.mul_sum,Finset.sum_mul,Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    unfold R
    ring
  simp_rw [h]
  have swap {ι : Type} [Fintype ι] {κ : Type} [Fintype κ]
      (f : ι → κ → Fin d → Fin d → ℂ) :
      (∑ i, ∑ j, ∑ k, ∑ l, f i j k l) = ∑ k, ∑ l, ∑ i, ∑ j, f i j k l := by
    calc
      _ = ∑ i, ∑ k, ∑ j, ∑ l, f i j k l :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ k, ∑ i, ∑ j, ∑ l, f i j k l := Finset.sum_comm
      _ = ∑ k, ∑ i, ∑ l, ∑ j, f i j k l :=
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun k _ => Finset.sum_comm
  rw [swap R]
  simp only [gram,Finset.sum_mul,Finset.mul_sum,R]

end OMA.HodgeKodaira.Pairing
