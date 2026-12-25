import HSPRegularSmooth

/-! Entrywise smoothness of the inverse using the adjugate formula. -/
noncomputable section
namespace OMA.HodgeKodaira.Pairing
open OMA.S_wp_hodge_conjecture OMA.FS OMA.FS.Projector OMA.HodgeLefschetz OMA.HodgeFiniteness
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace ContDiff
variable {n d : ℕ} {Y : Set (HSpace n)} {L B : HolLine Y d} {p : Finset (Patch L)}
variable (P : WeightedCover p) (C : ∀ i : ↥p, Chart i.val) (i j : ↥p)
variable {u : HChartSpace d}

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : E → Matrix (Fin d) (Fin d) ℂ} {x : E} {m : ℕ}

theorem matrix_det_smooth (h : ∀ r l, ContDiffAt ℝ m (fun y => A y r l) x) :
    ContDiffAt ℝ m (fun y => (A y).det) x := by
  simp_rw [Matrix.det_apply']
  apply ContDiffAt.sum
  intro σ _
  apply ContDiffAt.mul contDiffAt_const
  apply contDiffAt_prod
  exact fun a _ => h (σ a) a

theorem matrix_inverse_smooth (h : ∀ r l, ContDiffAt ℝ m (fun y => A y r l) x)
    (hx : (A x).det ≠ 0) (r l : Fin d) :
    ContDiffAt ℝ m (fun y => (A y)⁻¹ r l) x := by
  simp_rw [Matrix.inv_def,Matrix.smul_apply,smul_eq_mul,Ring.inverse_eq_inv,Matrix.adjugate_apply]
  apply ((matrix_det_smooth h).inv hx).mul
  apply matrix_det_smooth
  intro a b
  by_cases ha : a = l
  · subst a
    simp only [Matrix.updateRow_self]
    exact contDiffAt_const
  · simp only [Matrix.updateRow_ne ha]
    exact h a b
end

theorem inverse_smooth (ha : u ∈ Active P i) (r l : Fin d) (m : ℕ) :
    ContDiffAt ℝ m (fun x => (gramMatrix P C i x)⁻¹ r l) u :=
  matrix_inverse_smooth (A := gramMatrix P C i) (fun a b => gram_smooth P C i ha a b m)
    (gram_det_ne P C i ha) r l

end OMA.HodgeKodaira.Pairing
