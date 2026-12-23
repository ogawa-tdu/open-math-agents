import HodgeFermatKoppelmanGlobalPrimitive
import HodgeFermatKoppelmanSourceOverlap

/-! Common refinement of two source partitions preserves the integrated
three-form at each point, including points in the source support. -/
namespace OMA.FermatFourfold.Pham.KoppelmanOff
open ResidueCharts Martinelli MeasureTheory Set
noncomputable section
set_option maxRecDepth 4096

/-- Source and target charts may be changed independently, including when
their coordinates represent the same projective point. -/
theorem lerayChartForm_two_point_overlap (A A' B B' : ProjectiveChart) {a y : V}
    (ha : a ∈ (A.transition A').source) (hy : y ∈ (B.transition B').source) :
    (fderiv ℂ (A.transition A') a).det •
      B.pullThree B' (lerayChartForm A' B' (A.transition A' a)) y = lerayChartForm A B a y := by
  rw [lerayChartForm_target_overlap A' B B' _ hy,lerayChartForm_source_overlap A A' B ha y]

private def refineCoeff (P Q : ChartPartition fermatChart) (f : ProjectiveTopForm)
    (i : P.indices) (j : Q.indices) (a : V) : ℂ :=
  (Q.weight j (i.val.point a) : ℂ) * weightedTopCoeff P f i a

private theorem refineCoeff_on (P Q : ChartPartition fermatChart) (f : ProjectiveTopForm)
    (i : P.indices) (j : Q.indices) {a : V} (ha : a ∈ i.val.target) :
    refineCoeff P Q f i j a = (Q.weight j (i.val.point a) : ℂ) *
      (P.weight i (i.val.point a) * f.coeff i a) := by
  have ha' : a ∈ (fermatChart i).target := ha
  simp only [refineCoeff,weightedTopCoeff,indicator_of_mem ha,ChartPartition.chartWeight,
    chartTest,indicator_of_mem ha',Complex.real_smul,mul_one,i.val.symm_coe ha]

private theorem refine_zero (P Q : ChartPartition fermatChart) (f : ProjectiveTopForm)
    (i : P.indices) (j : Q.indices) {a : V} (ha : a ∉ (i.val.transition j.val).source) :
    refineCoeff P Q f i j a = 0 := by
  by_cases ht : a ∈ i.val.target
  · have hn : i.val.point a ∉ tsupport (Q.weight j) := by
      rw [← i.val.symm_coe ht]
      exact fun h => ha ⟨ht,Q.subordinate j h⟩
    simp [refineCoeff,image_eq_zero_of_notMem_tsupport hn]
  · simp [refineCoeff,weightedTopCoeff,indicator_of_notMem ht]

private theorem refine_spec (P Q : ChartPartition fermatChart) (f : ProjectiveTopForm)
    (i : P.indices) (j : Q.indices) : Continuous (refineCoeff P Q f i j) ∧
    HasCompactSupport (refineCoeff P Q f i j) ∧ tsupport (refineCoeff P Q f i j) ⊆ i.val.target := by
  obtain ⟨hc,hk,ht⟩ := weightedTopCoeff_spec P f i
  have hs : tsupport (refineCoeff P Q f i j) ⊆ tsupport (weightedTopCoeff P f i) :=
    closure_mono (Function.support_mul_subset_right _ _)
  refine ⟨continuous_iff_continuousAt.mpr (fun a => ?_),hk.of_isClosed_subset (isClosed_tsupport _) hs,hs.trans ht⟩
  by_cases ha : a ∈ i.val.target
  · exact (Complex.continuous_ofReal.continuousAt.comp ((Q.smooth j).continuous.continuousAt.comp
      ((i.val.point_smoothOn 1).continuousOn.continuousAt (i.val.hol.1.mem_nhds ha)))).mul hc.continuous.continuousAt
  · exact (continuousAt_const (y := (0:ℂ))).congr (notMem_tsupport_iff_eventuallyEq.mp (fun h => ha (ht (hs h)))).symm

private theorem integral_refine_swap (P Q : ChartPartition fermatChart) (f : ProjectiveTopForm)
    (B : ProjectiveChart) (y : V) (i : P.indices) (j : Q.indices) :
    sourcePrimitive i B (refineCoeff P Q f i j) y = sourcePrimitive j B (refineCoeff Q P f j i) y := by
  let A := i.val
  let C := j.val
  let T := A.transition C
  let G (a : V) := refineCoeff P Q f i j a • lerayChartForm A B a y
  let H (b : V) := refineCoeff Q P f j i b • lerayChartForm C B b y
  have eG : (∫ a in T.source, G a) = ∫ a, G a :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun a ha => by ext v; simp [G,refine_zero P Q f i j ha]
  have eH : (∫ b in T.target, H b) = ∫ b, H b :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun b hb => by
      have hn : b ∉ (C.transition A).source := hb
      ext v
      simp [H,refine_zero Q P f j i hn]
  have sub := integral_target_eq_integral_abs_det_fderiv_smul (f := T) volume
    (fun a ha => ((A.transition_hol C ha).restrictScalars ℝ).hasFDerivAt) H
  unfold sourcePrimitive
  congr 1
  change (∫ a, G a) = ∫ b, H b
  rw [← eG,← eH,sub]
  apply setIntegral_congr_fun T.open_source.measurableSet
  intro a ha
  change G a = |(fderiv ℝ (A.transition C) a).det| • H (T a)
  rw [abs_of_pos (A.transition_det_pos C ha)]
  apply lerayChartForm_source_density A C B ha
  rw [refineCoeff_on P Q f i j ha.1,refineCoeff_on Q P f j i (T.map_source ha).1]
  rw [f.overlap A C a ha, A.transition_point_eq C ha]
  unfold ProjectiveChart.antiMultiplier
  ring

private theorem sum_refinement (P Q : ChartPartition fermatChart) (f : ProjectiveTopForm)
    (B : ProjectiveChart) {y : V} (hy : y ∈ B.target) (i : P.indices) :
    (∑ j : Q.indices, sourcePrimitive i B (refineCoeff P Q f i j) y) =
      sourcePrimitive i B (weightedTopCoeff P f i) y := by
  have hi (j : Q.indices) : Integrable (fun a => refineCoeff P Q f i j a • lerayChartForm i B a y) := by
    obtain ⟨hc,hk,ht⟩ := refine_spec P Q f i j
    exact sourceForm_integrable i B hy hc hk ht
  simp only [sourcePrimitive,← Finset.smul_sum,← integral_finsetSum _ (fun j _ => hi j)]
  congr 1
  apply integral_congr_ae
  refine .of_forall fun a => ?_
  ext v
  change (∑ j : Q.indices, refineCoeff P Q f i j a • lerayChartForm i B a y) v = _
  simp only [ContinuousAlternatingMap.sum_apply,ContinuousAlternatingMap.smul_apply,smul_eq_mul,← Finset.sum_mul]
  by_cases ha : a ∈ i.val.target
  · have h : (∑ j : Q.indices, (Q.weight j (i.val.point a) : ℂ)) = 1 := by
      rw [← Complex.ofReal_sum,← i.val.symm_coe ha,Q.sum_one,Complex.ofReal_one]
    simp only [refineCoeff,← Finset.sum_mul,h,one_mul]
  · simp [refineCoeff,weightedTopCoeff,indicator_of_notMem ha]

/-- The value of the global primitive is independent of the finite source
partition. Its coordinates can be compared in any target chart. -/
theorem globalPrimitive_partition_independent (P Q : ChartPartition fermatChart)
    (f : ProjectiveTopForm) (B : ProjectiveChart) {y : V} (hy : y ∈ B.target) :
    (globalPrimitive P f).chart B y = (globalPrimitive Q f).chart B y := by
  change (∑ i : P.indices, _) = ∑ j : Q.indices, _
  calc
    _ = ∑ i : P.indices, ∑ j : Q.indices, sourcePrimitive i B (refineCoeff P Q f i j) y :=
      Finset.sum_congr rfl fun i _ => (sum_refinement P Q f B hy i).symm
    _ = ∑ j : Q.indices, ∑ i : P.indices, sourcePrimitive j B (refineCoeff Q P f j i) y := by
      simp_rw [integral_refine_swap P Q f B y]
      rw [Finset.sum_comm]
    _ = _ := Finset.sum_congr rfl fun j _ => sum_refinement Q P f B hy j

end
end OMA.FermatFourfold.Pham.KoppelmanOff
