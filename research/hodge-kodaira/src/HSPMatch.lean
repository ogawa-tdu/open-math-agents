import HSPRaw
import HSPJet
import HSPRegular

/-! The actual coefficients of the adjoint read in one chart.
They depend on the atlas and cutoff alone. -/
noncomputable section
namespace OMA.HodgeKodaira.Pairing
open OMA.S_wp_hodge_conjecture OMA.FS OMA.FS.Projector OMA.HodgeLefschetz
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace ContDiff
variable {n d : ℕ} {Y : Set (HSpace n)} {L B : HolLine Y d} {p : Finset (Patch L)}

open LocalEnergy
variable {P : WeightedCover p} {i : ↥p} (c : Coefficients P i)
    (F : Frames L B) (M : HermMetric B) (s r : SmoothSec B)
variable (C : ∀ j : ↥p, Chart j.val) {φ b : HChartSpace d → ℝ}

variable (P i) in
def action (x : HChartSpace d) (j : Fin d) :=
  ∑ l, gram P C i x j l * dbAt (i := i) F r l x

structure Realizes (c : Coefficients P i) (C : ∀ j : ↥p, Chart j.val) : Prop where
  mat : ∀ x ∈ tsupport c.χ, ∀ j l, c.V j l x = (c.χ x : ℂ) * gram P C i x j l
  scalar : ∀ x ∈ tsupport c.χ, c.H none x = (c.χ x : ℂ) * (vol P C i x : ℂ)
  lower : ∀ x ∈ tsupport c.χ, ∀ l, c.H (some l) x =
    -∑ j, grad c.χ j x * gram P C i x j l

theorem row_formula (a : Realizes c C) {x} (hx : x ∈ tsupport c.χ) (j : Fin d) :
    row c F r j x = (c.χ x : ℂ) * action (P := P) (i := i) F r C x j := by
  simp only [row,action,a.mat x hx,Finset.mul_sum,mul_assoc]

theorem forcing_formula (a : Realizes c C) {x} (hx : x ∈ tsupport c.χ) :
    forcing c F s r x =
      (c.χ x : ℂ) * (vol P C i x : ℂ) * valAt (i := i) F s x -
        ∑ j, grad c.χ j x * action (P := P) (i := i) F r C x j := by
  simp only [forcing,a.scalar x hx,a.lower x hx,action,neg_mul,Finset.sum_neg_distrib,
    Finset.sum_mul,Finset.mul_sum,mul_assoc,sub_eq_add_neg]
  rw [Finset.sum_comm]

theorem action_cont (j : Fin d) :
    ContinuousOn (fun x => action (P := P) (i := i) F r C x j) (Active P i) := by
  have hu : Active P i ⊆ i.val.U := fun _ hx => i.val.sub (interior_subset hx.1)
  exact continuousOn_finsetSum _ fun l _ =>
    (gram_cont P C i j l).mul ((F.db_cont r i.val l).mono hu)

def term₀ (b : HChartSpace d → ℝ) (x : HChartSpace d) : ℂ :=
  (vol P C i x : ℂ) * valAt (i := i) F s x * ((c.χ x : ℂ) * b x)

def term₁ (φ b : HChartSpace d → ℝ) (x : HChartSpace d) (j : Fin d) : ℂ :=
  action (P := P) (i := i) F r C x j * ((b x : ℂ) * grad c.χ j x +
    (c.χ x : ℂ) * (grad b j x + (b x : ℂ) * grad φ j x))

theorem term₀_int (hb : ContDiff ℝ ∞ b) :
    IntegrableOn (term₀ c F s C b) (tsupport c.χ) := by
  have hu : tsupport c.χ ⊆ i.val.U := fun _ hx => i.val.sub (interior_subset (c.active hx).1)
  have h₀ := Complex.continuous_ofReal.comp_continuousOn ((vol_cont P C i).mono c.active)
  have h₁ := (Complex.continuous_ofReal.comp c.smoothχ.continuous).mul
    (Complex.continuous_ofReal.comp hb.continuous)
  exact ((h₀.mul ((F.section_cont s i.val).mono hu)).mul h₁.continuousOn).integrableOn_compact
    c.compactχ.isCompact

theorem term₁_int (sm : ∀ k : ℕ, ContDiff ℝ k φ) (hb : ContDiff ℝ ∞ b) :
    IntegrableOn (fun x => ∑ j, term₁ c F r C φ b x j) (tsupport c.χ) := by
  have dχ : ∀ k : ℕ, ContDiff ℝ k c.χ := fun _ => c.smoothχ.of_le (WithTop.coe_le_coe.mpr le_top)
  have h : ∀ k : ℕ, ContDiff ℝ k b := fun _ => hb.of_le (WithTop.coe_le_coe.mpr le_top)
  have hχ := Complex.continuous_ofReal.comp c.smoothχ.continuous
  have b₀ := Complex.continuous_ofReal.comp hb.continuous
  refine integrable_finsetSum _ fun j _ => ?_
  have k := (b₀.mul (smooth_grad dχ j 0).continuous).add (hχ.mul
    ((smooth_grad h j 0).continuous.add (b₀.mul (smooth_grad sm j 0).continuous)))
  exact (((action_cont (P := P) (i := i) F r C j).mono c.active).mul
    k.continuousOn).integrableOn_compact c.compactχ.isCompact

end OMA.HodgeKodaira.Pairing
