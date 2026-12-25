import HRXMain

noncomputable section
namespace OMA.HodgeKodaira.Pairing
open OMA.S_wp_hodge_conjecture OMA.FS OMA.FS.Projector OMA.HodgeLefschetz
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace ContDiff
variable {n d : ℕ} {Y : Set (HSpace n)} {L B : HolLine Y d} {p : Finset (Patch L)}

structure Chart (a : Patch L) where
  inv : HSpace n → HChartSpace d
  smooth : ∀ x ∈ a.W, ∀ k : ℕ, ContDiffAt ℝ k inv x
  right : ∀ x ∈ Y ∩ a.W, inv x ∈ interior a.K ∧ a.point (inv x) = x
  inj : InjOn a.point a.K

variable (P : WeightedCover p) (C : ∀ i : ↥p, Chart i.val) (i j : ↥p)

def domain : Set (HChartSpace d) := interior i.val.K ∩ i.val.point ⁻¹' j.val.W
def coord := (C j).inv ∘ i.val.point
def jac (u : HChartSpace d) := |(fderiv ℝ (coord C i j) u).det|
def back (u : HChartSpace d) (r : Fin d) : HChartSpace d :=
  fderiv ℝ (coord C j i) (coord C i j u) (axis r)
open scoped Classical in
def ratio (u : HChartSpace d) : ℝ :=
  if u ∈ domain i j then jac C i j u * P.ρ j (i.val.point u) else 0
def gram (u : HChartSpace d) (r l : Fin d) : ℂ :=
  ∑ j : ↥p, (ratio P C i j u : ℂ) *
    ∑ k : Fin d, back C i j u k r * star (back C i j u k l)
def vol (u : HChartSpace d) : ℝ := ∑ j : ↥p, ratio P C i j u

end OMA.HodgeKodaira.Pairing
