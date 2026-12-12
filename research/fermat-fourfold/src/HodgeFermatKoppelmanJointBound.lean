import HodgeFermatKoppelmanOffRegular
import HodgeFermatKoppelmanTargetTest
import Mathlib.MeasureTheory.Group.Prod

/-! A uniform diagonal bound in the two chart variables. The cleared numerator
is locally Lipschitz across the diagonal and vanishes on it. Haar measure is
preserved by the shear from the two points to the source and their difference. -/
namespace OMA.FermatFourfold.Pham.KoppelmanOff
open ResidueCharts Martinelli MeasureTheory Metric Filter Set
open scoped Topology
noncomputable section
set_option maxRecDepth 4096

private theorem chartNumerator_diag (A : ProjectiveChart) (a : V) (v : Fin 3 → V) :
    chartNumerator A A v (a,a) = 0 := by
  simp only [chartNumerator,sub_self,map_zero]
  exact mul_eq_zero_of_right _ (determinant.map_coord_zero (1 : Fin 5) rfl)

theorem lerayChartForm_uniform_bound (A : ProjectiveChart) {a : V} (ha : a ∈ A.target)
    (v : Fin 3 → V) :
    ∃ r > 0, ∃ C ≥ 0, ball a r ⊆ A.target ∧ ∀ x ∈ ball a r, ∀ y ∈ ball a r,
      ‖lerayChartForm A A x y v‖ ≤ C / ‖y-x‖^7 := by
  obtain ⟨c,T,hT,hLip⟩ := (chartNumerator_smooth A A (p := (a,a)) ha ha v).exists_lipschitzOnWith
  obtain ⟨r,hr,hB⟩ := Metric.mem_nhds_iff.mp (inter_mem hT
    ((A.hol.1.prod A.hol.1).mem_nhds (show (a,a) ∈ A.target ×ˢ A.target from ⟨ha,ha⟩)))
  have hin {x y : V} (hx : x ∈ ball a r) (hy : y ∈ ball a r) : (x,y) ∈ ball (a,a) r := by
    rw [← ball_prod_same]
    exact ⟨hx,hy⟩
  refine ⟨r,hr,16*(c:ℝ),by positivity,fun x hx => (hB (hin hx hx)).2.1,?_⟩
  intro x hx y hy
  rw [lerayChartForm_quotient]
  by_cases he : y = x
  · subst y; simp [chartNumerator_diag]
  have hpos : 0 < ‖y-x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr he)
  have hlow := (norm_sq_le (y-x)).trans (KoppelmanGram.chart_lower_bound A x y)
  have hgp : 0 < KoppelmanGram.gram (A.lift x) (A.lift y) := by nlinarith [sq_pos_of_pos hpos]
  have hpow := pow_le_pow_left₀ (sq_nonneg ‖y-x‖) hlow 4
  have hp : ‖y-x‖^8 ≤ 16*(KoppelmanGram.gram (A.lift x) (A.lift y))^4 := by
    simpa only [← pow_mul, mul_pow, show (2:ℝ)^4 = 16 by norm_num] using hpow
  have hn := hLip.dist_le_mul (x := (x,y)) (y := (x,x)) (hB (hin hx hy)).1 (hB (hin hx hx)).1
  rw [chartNumerator_diag,dist_zero_right,dist_prod_same_left,dist_eq_norm] at hn
  rw [norm_div,norm_pow,Complex.norm_real,Real.norm_of_nonneg hgp.le]
  apply (div_le_div_iff₀ (pow_pos hgp 4) (pow_pos hpos 7)).mpr
  calc
    _ ≤ ((c:ℝ)*‖y-x‖)*‖y-x‖^7 := by gcongr
    _ = (c:ℝ)*‖y-x‖^8 := by ring
    _ ≤ (c:ℝ)*(16*(KoppelmanGram.gram (A.lift x) (A.lift y))^4) := by gcongr
    _ = _ := by ring

private theorem bound_integrableOn_ball (a : V) {r C : ℝ} (hc : 0 ≤ C)
    {K : V × V → ℂ}
    (hm : AEStronglyMeasurable K (volume.restrict (ball a r ×ˢ ball a r)))
    (hb : ∀ x ∈ ball a r, ∀ y ∈ ball a r, ‖K (x,y)‖ ≤ C / ‖y-x‖^7) :
    IntegrableOn K (ball a r ×ˢ ball a r) := by
  let major (v : V) : ℝ := C * ‖v‖ ^ (-(7:ℝ))
  have hmajor : IntegrableOn major (ball 0 (2*r)) := by
    apply integrableOn_ball_of_norm_le_rpow (μ := volume) (C := C) (α := 7)
      (by rw [real_dimension]; decide) (by rw [real_dimension]; norm_num)
    · exact .of_forall fun v => (Real.norm_of_nonneg (by dsimp [major]; positivity)).le
    · exact (show Measurable major by dsimp [major]; fun_prop).aestronglyMeasurable
  have h1 : IntegrableOn (fun _ : V => (1 : ℝ)) (ball a r) := integrableOn_const measure_ball_lt_top.ne
  have hprod := (h1.integrable_indicator measurableSet_ball).mul_prod
    (hmajor.integrable_indicator measurableSet_ball)
  have hI := (measurePreserving_prod_sub (volume : Measure V) volume).integrable_comp_of_integrable hprod
  apply hI.integrableOn.mono' hm
  filter_upwards [ae_restrict_mem (measurableSet_ball.prod measurableSet_ball)] with p hp
  have hdist : dist p.2 p.1 < 2*r := by
    have h := dist_triangle p.2 a p.1
    rw [dist_comm a p.1] at h
    linarith [mem_ball.mp hp.1,mem_ball.mp hp.2]
  have hd : p.2-p.1 ∈ ball 0 (2*r) := by simpa [mem_ball,dist_eq_norm] using hdist
  change ‖K p‖ ≤ (ball a r).indicator _ p.1 * (ball (0:V) (2*r)).indicator major (p.2-p.1)
  rw [indicator_of_mem hp.1,indicator_of_mem hd,one_mul]
  simpa [major, Real.rpow_neg (norm_nonneg _), Real.rpow_ofNat, div_eq_mul_inv] using hb _ hp.1 _ hp.2

/-- The two point chart coefficient is jointly locally integrable in source
and target. In particular it is absolutely integrable on compact rectangles
that meet the diagonal. -/
theorem lerayChartForm_joint_locallyIntegrable (A : ProjectiveChart) (v : Fin 3 → V) :
    LocallyIntegrableOn (fun p : V × V => lerayChartForm A A p.1 p.2 v) (A.target ×ˢ A.target) := by
  let D := A.target ×ˢ A.target
  let U := D ∩ {p : V × V | p.1 ≠ p.2}
  let K (p : V × V) := lerayChartForm A A p.1 p.2 v
  have hD : IsOpen D := A.hol.1.prod A.hol.1
  have hU : IsOpen U := hD.inter (isOpen_ne_fun continuous_fst continuous_snd)
  have hcont : ContinuousOn K U := by
    intro p hp
    have hn : A.point p.1 ≠ A.point p.2 := fun he => hp.2 (by simpa only [A.coord_point] using congrArg A.coord he)
    exact ((lerayChartForm_jointSmooth A A hp.1.1 hp.1.2 hn).continuousAt.eval_const v).continuousWithinAt
  rintro ⟨x,y⟩ hxy
  by_cases he : x = y
  · subst y
    obtain ⟨r,hr,C,hC,hsub,hbound⟩ := lerayChartForm_uniform_bound A hxy.1 v
    let P := ball x r ×ˢ ball x r
    have hP : MeasurableSet P := measurableSet_ball.prod measurableSet_ball
    have hn : ContinuousOn (chartNumerator A A v) P :=
      fun p hp => (chartNumerator_smooth A A (hsub hp.1) (hsub hp.2) v).continuousAt.continuousWithinAt
    have hG : ContinuousOn (fun p : V × V => (KoppelmanGram.gram (A.lift p.1) (A.lift p.2) : ℂ)^4) P := by
      have hw : ContinuousOn (fun p : V × V => A.lift p.1) P :=
        A.hol.2.1.continuousOn.comp continuousOn_fst (fun p hp => hsub hp.1)
      have hz : ContinuousOn (fun p : V × V => A.lift p.2) P :=
        A.hol.2.1.continuousOn.comp continuousOn_snd (fun p hp => hsub hp.2)
      unfold KoppelmanGram.gram KoppelmanGram.minor
      fun_prop
    have hm : AEStronglyMeasurable K (volume.restrict P) := by
      simp only [K,lerayChartForm_quotient]
      exact ((hn.aestronglyMeasurable hP).aemeasurable.div
        (hG.aestronglyMeasurable hP).aemeasurable).aestronglyMeasurable
    exact ⟨P, mem_nhdsWithin_of_mem_nhds ((isOpen_ball.prod isOpen_ball).mem_nhds
      ⟨mem_ball_self hr,mem_ball_self hr⟩),bound_integrableOn_ball x hC hm hbound⟩
  · have hmem : (x,y) ∈ U := ⟨hxy,he⟩
    have h := hcont.locallyIntegrableOn hU.measurableSet (x,y) hmem (μ := volume)
    change IntegrableAtFilter K (𝓝[D] (x,y)) volume
    rw [hU.nhdsWithin_eq hmem] at h
    rwa [hD.nhdsWithin_eq hxy]

end
end OMA.FermatFourfold.Pham.KoppelmanOff
