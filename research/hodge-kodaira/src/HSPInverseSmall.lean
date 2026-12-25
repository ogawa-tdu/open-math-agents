import HSPInverse

/-! A uniform tolerance for replacing the identity by the inverse density.
The closed ball in the sup norm matches the entrywise hypothesis. -/
noncomputable section
namespace OMA.HodgeKodaira.Pairing
open OMA.S_wp_hodge_conjecture OMA.FS OMA.FS.Projector OMA.HodgeLefschetz OMA.HodgeFiniteness
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace ContDiff
variable {n d : ℕ} {Y : Set (HSpace n)} {L B : HolLine Y d} {p : Finset (Patch L)}
variable (P : WeightedCover p) (C : ∀ i : ↥p, Chart i.val) (i j : ↥p)
variable {u : HChartSpace d}

theorem inverse_small (d : ℕ) : ∃ ε : ℝ, 0 < ε ∧ ∀ G : Matrix (Fin d) (Fin d) ℂ,
    (∀ j l, ‖G j l - (if j = l then 1 else 0)‖ ≤ ε) →
    sqMat (fun j l => (1 - G⁻¹) j l) ≤ 1/8 := by
  let E := Fin d → Fin d → ℂ
  let A : E → Matrix (Fin d) (Fin d) ℂ := Matrix.of
  let e : E := fun j l => if j = l then 1 else 0
  have he : A e = 1 := by ext j l; exact Matrix.one_apply.symm
  have hi (j l : Fin d) : ContinuousAt (fun x => (A x)⁻¹ j l) e := by
    have h (r s : Fin d) : ContDiffAt ℝ (0 : ℕ) (fun x => A x r s) e :=
      contDiffAt_pi.mp (contDiffAt_pi.mp (contDiffAt_id (x := e)) r) s
    exact (matrix_inverse_smooth h (by rw [he,Matrix.det_one]; exact one_ne_zero) j l).continuousAt
  let F (x : E) := sqMat (fun j l => (1 - (A x)⁻¹) j l)
  have hF : ContinuousAt F e := by
    unfold F sqMat ContinuousAt
    apply tendsto_finsetSum
    intro j _
    apply tendsto_finsetSum
    intro l _
    exact ((continuousAt_const (y := (1 : Matrix (Fin d) (Fin d) ℂ) j l)).sub (hi j l)).norm.pow 2
  have hz : F e = 0 := by simp [F,sqMat,he]
  have p : F e < 1/8 := by rw [hz]; norm_num
  obtain ⟨ε,hε,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hF.eventually (gt_mem_nhds p))
  refine ⟨ε,hε,fun G hG => ?_⟩
  have hm : (fun j l => G j l) ∈ Metric.closedBall e ε := by
    rw [Metric.mem_closedBall,dist_eq_norm,pi_norm_le_iff_of_nonneg hε.le]
    intro j
    rw [pi_norm_le_iff_of_nonneg hε.le]
    exact hG j
  exact (hsub hm).le

end OMA.HodgeKodaira.Pairing
