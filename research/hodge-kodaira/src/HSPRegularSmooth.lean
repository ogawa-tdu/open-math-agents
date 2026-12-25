import HSPRegularGram
import HEJacDet

/-! The effective density and inverse metric coefficients are smooth.
The support of each partition weight lets us avoid nonsmooth chart boundaries. -/
noncomputable section
namespace OMA.HodgeKodaira.Pairing
open OMA.S_wp_hodge_conjecture OMA.FS OMA.FS.Projector OMA.HodgeLefschetz OMA.HodgeFiniteness
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace ContDiff
variable {n d : ℕ} {Y : Set (HSpace n)} {L B : HolLine Y d} {p : Finset (Patch L)}
variable (P : WeightedCover p) (C : ∀ i : ↥p, Chart i.val) (i j : ↥p)
variable {u : HChartSpace d}

theorem coord_nonsing (h : u ∈ domain i j) : (fderiv ℝ (coord C i j) u).det ≠ 0 := by
  have hloc : j.val.point ∘ coord C i j =ᶠ[𝓝 u] i.val.point :=
    ((open_overlap i j).eventually_mem h).mono fun _ hz => (transport_mem C i j hz).2
  have hd : DifferentiableAt ℝ j.val.point (coord C i j u) :=
    ((chart_smooth j.val.hg 1).contDiffAt
      (j.val.hg.1.mem_nhds (j.val.sub (interior_subset (transport_mem C i j h).1)))).differentiableAt
        (by simp)
  have eq := hloc.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ hd (coord_differentiable C i j h)] at eq
  have hinj : Function.Injective (fderiv ℝ (coord C i j) u) := by
    intro v w hw
    apply i.val.imm u (i.val.sub (interior_subset h.1))
    change fderiv ℝ i.val.point u v = fderiv ℝ i.val.point u w
    rw [← eq]
    exact congrArg (fderiv ℝ j.val.point (coord C i j u)) hw
  change LinearMap.det (fderiv ℝ (coord C i j) u).toLinearMap ≠ 0
  exact fun hz => LinearMap.det_eq_zero_iff_ker_ne_bot.mp hz (LinearMap.ker_eq_bot.mpr hinj)

theorem jac_smooth (h : u ∈ domain i j) (m : ℕ) : ContDiffAt ℝ m (jac C i j) u := by
  have hd : ContDiff ℝ m (fun A : HChartSpace d →L[ℝ] HChartSpace d => A.det) :=
    OMA.HodgeGreen.Regularity.family_det (A := id) contDiff_id
  have hc := (coord_contDiff C i j h (m+1)).fderiv_right (m := m) (by simp)
  exact (hd.contDiffAt.comp u hc).abs (coord_nonsing C i j h)

theorem ratio_smooth (ha : u ∈ Active P i) (m : ℕ) : ContDiffAt ℝ m (ratio P C i j) u := by
  by_cases h : u ∈ domain i j
  · have hp : ContDiffAt ℝ m i.val.point u :=
      (chart_smooth i.val.hg m).contDiffAt
        (i.val.hg.1.mem_nhds (i.val.sub (interior_subset h.1)))
    apply ((jac_smooth C i j h m).mul
      ((P.smooth j m).contDiffAt.comp u hp)).congr_of_eventuallyEq
    filter_upwards [(open_overlap i j).eventually_mem h] with x hx
    simp [ratio,hx]
  · exact contDiffAt_const.congr_of_eventuallyEq (ratio_zero_near P C i j ha h)

theorem back_smooth (ha : u ∈ Active P i) (h : u ∈ domain i j) (k : Fin d) (m : ℕ) :
    ContDiffAt ℝ m (fun x => back C i j x k) u := by
  obtain ⟨hy,he⟩ := transport_mem C i j h
  have hb : coord C i j u ∈ domain j i :=
    ⟨hy,show j.val.point (coord C i j u) ∈ i.val.W by rw [he]; exact active_in_W P i ha⟩
  have cd := (coord_contDiff C j i hb (m+1)).fderiv_right (m := m) (by simp)
  exact (cd.clm_apply (contDiffAt_const (c := axis k))).comp u (coord_contDiff C i j h m)

theorem vol_smooth (ha : u ∈ Active P i) (m : ℕ) : ContDiffAt ℝ m (vol P C i) u := by
  unfold vol
  exact ContDiffAt.sum fun j _ => ratio_smooth P C i j ha m

theorem gram_smooth (ha : u ∈ Active P i) (r l : Fin d) (m : ℕ) :
    ContDiffAt ℝ m (fun x => gram P C i x r l) u := by
  unfold gram
  apply ContDiffAt.sum
  intro j _
  by_cases h : u ∈ domain i j
  · apply (Complex.ofRealCLM.contDiff.contDiffAt.comp u (ratio_smooth P C i j ha m)).mul
    apply ContDiffAt.sum
    intro k _
    have c := back_smooth P C i j ha h k m
    have e (a : Fin d) : ContDiffAt ℝ m (fun x => back C i j x k a) u :=
      (contDiffAt_pi.mp c) a
    exact (e r).mul (Complex.conjCLE.contDiff.contDiffAt.comp u (e l))
  · apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
    filter_upwards [ratio_zero_near P C i j ha h] with y hy
    simp [show ratio P C i j y = 0 from hy]

end OMA.HodgeKodaira.Pairing
