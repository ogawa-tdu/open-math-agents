import HPLMassLevi
import Chart

/-! Vanishing of the full complex Hessian of a log unit by polarization
of its harmonicity on affine complex lines. -/
noncomputable section
namespace OMA.HodgeLelong
open MeasureTheory Filter Set Metric Complex
open scoped Topology ContDiff

open scoped ComplexConjugate
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {φ w : ℂ × E → ℂ}
open OMA.HodgeFiniteness InnerProductSpace

private theorem line_second {x : ℂ × E} (h : ContDiffAt ℝ 2 w x) (u : ℂ × E) (v : ℂ) :
    second (fun z : ℂ => w (x + z • u)) v 0 =
      directional (v • u) (directional (v • u) w) x := by
  let L := ((ContinuousLinearMap.id ℂ ℂ).smulRight u).restrictScalars ℝ
  let l := fun z : ℂ => x + z • u
  have e : l 0 = x := by simp [l]
  have dl (z) : HasFDerivAt l L z := L.hasFDerivAt.const_add x
  have he : (fun z => fderiv ℝ (w ∘ l) z v) =ᶠ[𝓝 0]
      (directional (v • u) w ∘ l) := by
    have ht : Tendsto l (𝓝 0) (𝓝 x) := e ▸ (dl 0).continuousAt.tendsto
    filter_upwards [ht.eventually (h.eventually (by simp))] with z hz
    rw [fderiv_comp z (hz.differentiableAt (by norm_num)) (dl z).differentiableAt,
      (dl z).fderiv]
    rfl
  have hd : DifferentiableAt ℝ (directional (v • u) w) (l 0) := by
    rw [e]
    exact (((h.fderiv_right (m := 1) (by norm_num)).clm_apply
      contDiffAt_const)).differentiableAt (by simp)
  change fderiv ℝ (fun z => fderiv ℝ (w ∘ l) z v) 0 v = _
  rw [he.fderiv_eq, fderiv_comp 0 hd (dl 0).differentiableAt,(dl 0).fderiv,
    ContinuousLinearMap.comp_apply,e]
  rfl

variable [FiniteDimensional ℂ E] {U : Set (ℂ × E)} {g : ℂ × E → ℂ} {x : ℂ × E}

theorem smooth_log_unit (ho : IsOpen U) (hg : DifferentiableOn ℂ g U)
    (hx : x ∈ U) (hn : g x ≠ 0) : ContDiffAt ℝ 2 (fun p => (Real.log ‖g p‖ : ℂ)) x :=
  Complex.ofRealCLM.contDiff.contDiffAt.comp x
    ((((holomorphic_smooth ho hg 2).contDiffAt (ho.mem_nhds hx)).norm ℝ hn).log
      (norm_ne_zero_iff.mpr hn))

theorem fourLevi_log_unit (ho : IsOpen U) (hg : DifferentiableOn ℂ g U)
    (hx : x ∈ U) (hn : g x ≠ 0) (u v : ℂ × E) :
    fourLevi u v (fun p => (Real.log ‖g p‖ : ℂ)) x = 0 := by
  let w := fun p => (Real.log ‖g p‖ : ℂ)
  have h := smooth_log_unit ho hg hx hn
  let B := fderiv ℝ (fderiv ℝ w) x
  have diag (a : ℂ × E) : B a a + B (I • a) (I • a) = 0 := by
    let l := fun z : ℂ => x + z • a
    have e : l 0 = x := by simp [l]
    have dl : Differentiable ℂ l := by unfold l; fun_prop
    have ha : AnalyticAt ℂ (g ∘ l) 0 := by
      apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
      filter_upwards [(dl 0).continuousAt.eventually (ho.mem_nhds (e.symm ▸ hx))]
        with z hz using (hg.differentiableAt (ho.mem_nhds hz)).comp z (dl z)
    have hh : HarmonicAt (w ∘ l) 0 :=
      (ha.harmonicAt_log_norm (by simp [e,hn])).comp_CLM Complex.ofRealCLM
    have hh' : lap (w ∘ l) 0 = 0 := by rw [lap_eq hh.1,hh.2.eq_of_nhds];rfl
    change lap (fun z : ℂ => w (x + z • a)) 0 = 0 at hh'
    rw [lap,line_second h,line_second h,one_smul,directional_eq_hessian h,
      directional_eq_hessian h] at hh'
    exact hh'
  have cross (a b : ℂ × E) : B a b + B (I • a) (I • b) = 0 := by
    have r := diag (a+b)
    have sy (p q) : B p q = B q p := h.isSymmSndFDerivAt (by simp) p q
    simp only [smul_add,map_add,add_apply,sy b a,sy (I • b) (I • a)] at r
    apply mul_left_cancel₀ (show (2:ℂ) ≠ 0 by norm_num)
    linear_combination r - diag a - diag b
  have d := cross u (I • v)
  rw [smul_smul,I_mul_I,neg_smul,one_smul,map_neg] at d
  simp only [fourLevi,directional_eq_hessian h]
  change (B u v + B (I • u) (I • v)) + I * (B u (I • v) - B (I • u) v) = 0
  rw [cross,sub_eq_add_neg,d,mul_zero,add_zero]


end OMA.HodgeLelong
