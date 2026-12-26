import HPLBase

/-! Each local frame is indexed by a coordinate maximal at the centre.
The other charts it can meet have a ratio bounded away from zero.
We shrink so all the relevant ratios have logs of small oscillation. -/

noncomputable section
namespace OMA.HodgeKodaira
open OMA.S_wp_hodge_conjecture OMA.HodgeLefschetz OMA.HodgePD OMA.HodgeCut OMA.HodgeFourCycles OMA.HodgeBlocks
open Set Filter
open scoped Topology
variable {n d : ℕ} {Y : Set (HSpace n)}
namespace StandardLog

def branch (a z : ℂ) : ℂ :=
  (Complex.log (z / a) + Complex.log a) / (2 * Real.pi * Complex.I)

def Fits (a z : ℂ) : Prop :=
  a ≠ 0 ∧ z / a ∈ Complex.slitPlane ∧ dist (branch a z) (branch a a) < 1/10

theorem exp_branch {a z : ℂ} (h : Fits a z) (hz : z ≠ 0) : expZ (branch a z) = z := by
  have hn : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  rw [branch,expZ,div_mul_cancel₀ _ hn,Complex.exp_add,
    Complex.exp_log (div_ne_zero hz h.1),Complex.exp_log h.1,div_mul_cancel₀ _ h.1]

theorem around (a : ℂ) : ∀ᶠ z in 𝓝 a, ‖z‖ < 1/3 ∨ Fits a z := by
  by_cases ha : a = 0
  · subst a
    exact (continuousAt_id.norm.eventually (gt_mem_nhds (by simp : ‖id (0 : ℂ)‖ < 1/3))).mono
      fun _ h => Or.inl h
  have hs : a / a ∈ Complex.slitPlane := by
    rw [div_self ha]
    exact Complex.one_mem_slitPlane
  have hd : ContinuousAt (fun z : ℂ => z / a) a := continuousAt_id.div_const a
  have hb : ContinuousAt (branch a) a :=
    ((hd.clog hs).add continuousAt_const).div_const _
  filter_upwards [hd.eventually (Complex.isOpen_slitPlane.eventually_mem hs),
    hb.eventually (Metric.ball_mem_nhds (branch a a) (by norm_num : (0:ℝ) < 1/10))]
    with z hz hbz using Or.inr ⟨ha,hz,hbz⟩

theorem max_chart (hs : SmoothProj n d Y) (x : Y) :
    ∃ i : Fin (n+1), x.val ∈ chartOpen i ∧ ∀ j, ‖ratio i j x.val‖ < 2 := by
  obtain ⟨_,_,eq⟩ := hs.1
  obtain ⟨z,hz,he,_⟩ := (eq x.val).mp x.property
  rw [← he]
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun i => ‖z i‖) Finset.univ_nonempty
  have hp : 0 < ‖z i‖ := by
    obtain ⟨k,hk⟩ := Function.ne_iff.mp hz
    exact (norm_pos_iff.mpr hk).trans_le (hi k (Finset.mem_univ _))
  refine ⟨i,(projPt_mem_chartOpen _ _).mpr (norm_pos_iff.mp hp),fun j => ?_⟩
  rw [ratio_projPt,norm_div,div_lt_iff₀ hp]
  exact (hi j (Finset.mem_univ _)).trans_lt (by linarith)

def Good (i : Fin (n+1)) (x y : HSpace n) : Prop :=
  y ∈ chartOpen i ∧ ∀ j, ‖ratio i j y‖ < 2 ∧
    (‖ratio i j y‖ < 1/3 ∨ Fits (ratio i j x) (ratio i j y))

theorem window (hs : SmoothProj n d Y) (x : Y) :
    ∃ (i : Fin (n+1)) (U : Set (HSpace n)), IsOpen U ∧ x.val ∈ U ∧ ∀ y ∈ U, Good i x.val y := by
  obtain ⟨i,hi,hb⟩ := max_chart hs x
  have hg : ∀ᶠ y in 𝓝 x.val, Good i x.val y := by
    refine ((chartOpen_isOpen i).eventually_mem hi).and (eventually_all.mpr fun j => ?_)
    have h : ContinuousAt (ratio i j) x.val :=
      (continuous_apply _).continuousAt.div (continuous_apply _).continuousAt hi
    exact (h.norm.eventually (gt_mem_nhds (hb j))).and (h.eventually (around _))
  obtain ⟨U,hU,ho,hx⟩ := mem_nhds_iff.mp hg
  exact ⟨i,U,ho,hx,fun _ hy => hU hy⟩

end StandardLog
end OMA.HodgeKodaira
