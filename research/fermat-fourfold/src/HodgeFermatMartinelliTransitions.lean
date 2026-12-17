import HodgeFermatMartinelliAtlas
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Complex

/-! Holomorphic change of local coordinates on the Fermat cubic.
The real Jacobian of each transition is the squared norm of its complex
Jacobian and is strictly positive throughout the overlap. -/
namespace OMA.FermatFourfold.Pham.ResidueCharts.ProjectiveChart
open OMA.S_wp_hodge_conjecture Filter
open scoped Topology
noncomputable section

variable (A B : ProjectiveChart)
def transition : OpenPartialHomeomorph (Fin 4 → ℂ) (Fin 4 → ℂ) :=
  A.toOpenPartialHomeomorph.symm.trans B.toOpenPartialHomeomorph

theorem transition_eq {z : Fin 4 → ℂ} (hz : z ∈ (A.transition B).source) :
    A.transition B z = B.coord (A.point z) := by
  change B.coord (A.toOpenPartialHomeomorph.symm z).val = _
  rw [A.symm_coe hz.1]

theorem transition_hol {z : Fin 4 → ℂ} (hz : z ∈ (A.transition B).source) :
    DifferentiableAt ℂ (A.transition B) z := by
  let free (k : Fin 4) := B.pivot.succAbove (B.solved.succAbove k)
  let g (y : Fin 4 → ℂ) (k : Fin 4) := A.lift y (free k) / A.lift y B.pivot
  have ratio {y : Fin 4 → ℂ} (hy : y ∈ (A.transition B).source) :
      A.transition B y = g y := by
    rw [A.transition_eq B hy]
    have hp : A.point y (B.pivot,B.pivot) ≠ 0 := by
      rw [← A.symm_coe hy.1]
      exact hy.2.1
    have hv := (diag_iff B.pivot (A.hol.2.2 y hy.1).1).mp hp
    funext k
    exact normalized_proj _ hv (free k)
  have hg := (A.hol.2.1 z hz.1).differentiableAt (A.hol.1.mem_nhds hz.1)
  have hp : A.point z (B.pivot,B.pivot) ≠ 0 := by
    rw [← A.symm_coe hz.1]
    exact hz.2.1
  have hv := (diag_iff B.pivot (A.hol.2.2 z hz.1).1).mp hp
  have hdiff : DifferentiableAt ℂ g z := by
    apply differentiableAt_pi.mpr
    intro k
    have component (j : Fin 6) : DifferentiableAt ℂ (fun y => A.lift y j) z :=
      (differentiableAt_apply (𝕜 := ℂ) j (A.lift z)).comp z hg
    simp only [g,div_eq_mul_inv]
    exact (component (free k)).mul ((component B.pivot).inv hv)
  apply hdiff.congr_of_eventuallyEq
  filter_upwards [(A.transition B).open_source.mem_nhds hz] with y hy
  exact ratio hy

theorem transition_det_ne {z : Fin 4 → ℂ} (hz : z ∈ (A.transition B).source) :
    (fderiv ℂ (A.transition B) z).det ≠ 0 := by
  let e := A.transition B
  have he : DifferentiableAt ℂ e z := A.transition_hol B hz
  have hi : DifferentiableAt ℂ e.symm (e z) := B.transition_hol A (e.map_source hz)
  have hc := hi.hasFDerivAt.comp z he.hasFDerivAt
  have hid : (e.symm ∘ e) =ᶠ[𝓝 z] id := by
    filter_upwards [e.open_source.mem_nhds hz] with w hw
    exact e.left_inv hw
  have hl := (hc.congr_of_eventuallyEq hid.symm).fderiv
  rw [fderiv_id] at hl
  have h := congrArg ContinuousLinearMap.det hl
  simp only [ContinuousLinearMap.det,ContinuousLinearMap.coe_id, LinearMap.det_id] at h
  intro hn
  change LinearMap.det (fderiv ℂ e z).toLinearMap = 0 at hn
  simp [hn] at h

theorem transition_real_det {z : Fin 4 → ℂ} (hz : z ∈ (A.transition B).source) :
    (fderiv ℝ (A.transition B) z).det = ‖(fderiv ℂ (A.transition B) z).det‖^2 := by
  rw [((A.transition_hol B hz).hasFDerivAt.restrictScalars ℝ).fderiv]
  simp [ContinuousLinearMap.det, LinearMap.det_restrictScalars, Algebra.norm_complex_eq,
    Complex.normSq_eq_norm_sq]

theorem transition_det_pos {z : Fin 4 → ℂ} (hz : z ∈ (A.transition B).source) :
    0 < (fderiv ℝ (A.transition B) z).det := by
  rw [A.transition_real_det B hz]
  exact sq_pos_of_pos (norm_pos_iff.mpr (A.transition_det_ne B hz))

/-- Reading a third chart after reading the second gives the direct transition. -/
theorem transition_cocycle (C : ProjectiveChart) {z : Fin 4 → ℂ}
    (hz : z ∈ (A.transition B).source) :
    B.transition C (A.transition B z) = A.transition C z := by
  let x := A.toOpenPartialHomeomorph.symm z
  have hB : x ∈ B.toOpenPartialHomeomorph.source := hz.2
  exact congrArg C.toOpenPartialHomeomorph (B.toOpenPartialHomeomorph.left_inv hB)

/-- On a triple overlap the positive Jacobians multiply. -/
theorem transition_det_cocycle (C : ProjectiveChart) {z : Fin 4 → ℂ}
    (hz : z ∈ (A.transition B).source) (hw : A.transition B z ∈ (B.transition C).source) :
    (fderiv ℝ (A.transition C) z).det =
      (fderiv ℝ (B.transition C) (A.transition B z)).det * (fderiv ℝ (A.transition B) z).det := by
  have h : (B.transition C ∘ A.transition B) =ᶠ[𝓝 z] A.transition C := by
    filter_upwards [(A.transition B).open_source.mem_nhds hz] with y hy
    exact A.transition_cocycle B C hy
  rw [← h.fderiv_eq, fderiv_comp z ((B.transition_hol C hw).restrictScalars ℝ)
    ((A.transition_hol B hz).restrictScalars ℝ)]
  exact LinearMap.det_comp _ _

end
end OMA.FermatFourfold.Pham.ResidueCharts.ProjectiveChart
