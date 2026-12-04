import HodgeFermatKoppelmanGlobalPrimitive
import HodgeFermatKoppelmanLiftTransition

/-! The mixed-chart diagonal pairing in the target coordinates. The
partition weights sum to one at the point of the projective cubic. -/
namespace OMA.FermatFourfold.Pham.KoppelmanOff
open OMA.S_wp_hodge_conjecture ResidueCharts Martinelli MeasureTheory Set
open scoped Topology
noncomputable section

/-- A localized top coefficient and a holomorphic test Jacobian supply the
real Jacobian in the target integral. Only values on the overlap enter. -/
theorem source_diagonal_substitution (A B : ProjectiveChart) {g k : V → ℂ}
    (hg : ∀ a ∈ (A.transition B).source, g a = k (A.transition B a) * A.antiMultiplier B a)
    (φ : V → ℂ) :
    (∫ a in (A.transition B).source, g a * (fderiv ℂ (A.transition B) a).det * φ (A.transition B a)) =
      ∫ y in (A.transition B).target, k y * φ y := by
  let T := A.transition B
  have h := integral_target_eq_integral_abs_det_fderiv_smul (f := T) volume
    (fun a ha => ((A.transition_hol B ha).restrictScalars ℝ).hasFDerivAt) (fun y => k y * φ y)
  refine (setIntegral_congr_fun T.open_source.measurableSet ?_).trans h.symm
  intro a ha
  have hd : A.antiMultiplier B a * (fderiv ℂ T a).det = ((fderiv ℝ T a).det : ℂ) := by
    rw [A.transition_real_det B ha,ProjectiveChart.antiMultiplier,Complex.star_def,
      ← Complex.normSq_eq_conj_mul_self]
    simp only [Complex.normSq_eq_norm_sq,Complex.ofReal_pow]
  change g a * (fderiv ℂ T a).det * φ (T a) = |(fderiv ℝ T a).det| • (k (T a) * φ (T a))
  rw [hg a ha, abs_of_pos (A.transition_det_pos B ha), Complex.real_smul, ← hd]
  ring

variable (P : ChartPartition fermatChart) (f : ProjectiveTopForm) (B : ProjectiveChart)

private def pairingWeight (i : P.indices) (y : V) : ℂ := P.weight i (B.point y)

private theorem weighted_transition (i : P.indices) {a : V} (ha : a ∈ (i.val.transition B).source) :
    weightedTopCoeff P f i a =
      (pairingWeight P B i (i.val.transition B a) * f.coeff B (i.val.transition B a)) *
        i.val.antiMultiplier B a := by
  have h₁ : a ∈ i.val.target := ha.1
  have h₂ : a ∈ (fermatChart i.val).target := ha.1
  rw [weightedTopCoeff,indicator_of_mem h₁,ChartPartition.chartWeight,chartTest,
    indicator_of_mem h₂,Complex.real_smul,mul_one,f.overlap i B a ha,pairingWeight,
    i.val.transition_point_eq B ha]
  rw [show ((fermatChart i).symm a : HSpace 5) = i.val.point a from i.val.symm_coe h₁]
  ring

/-- Summing the localized Dirac contributions recovers the full top
coefficient paired against every compactly supported target test. -/
theorem partition_source_pairing (φ : V → ℂ) (hφ : Continuous φ) (hs : HasCompactSupport φ)
    (ht : tsupport φ ⊆ B.target) :
    (∑ i : P.indices, ∫ a in (i.val.transition B).source, weightedTopCoeff P f i a *
      (fderiv ℂ (i.val.transition B) a).det * φ (i.val.transition B a)) =
      ∫ y : V, f.coeff B y * φ y := by
  let F (i : P.indices) (y : V) := (pairingWeight P B i y * f.coeff B y) * φ y
  have hI (i : P.indices) : Integrable (F i) := by
    have hw : ContinuousOn (pairingWeight P B i) B.target :=
      Complex.continuous_ofReal.comp_continuousOn
        ((P.smooth i).continuous.comp_continuousOn (B.point_smoothOn 1).continuousOn)
    apply (integrableOn_iff_integrable_of_support_subset
      ((Function.support_mul_subset_right _ _).trans (subset_tsupport φ))).mp
    exact ((hw.mul (f.regular B).continuousOn).mul hφ.continuousOn).mono ht |>.integrableOn_compact hs
  have hi (i : P.indices) :
      (∫ a in (i.val.transition B).source, weightedTopCoeff P f i a *
        (fderiv ℂ (i.val.transition B) a).det * φ (i.val.transition B a)) = ∫ y : V, F i y := by
    rw [source_diagonal_substitution i.val B (k := fun y => pairingWeight P B i y * f.coeff B y)
      (fun a ha => weighted_transition P f B i ha)]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    by_cases he : φ y = 0
    · simp [he]
    have hyB : y ∈ B.target := ht (subset_tsupport φ he)
    have he' : B.toOpenPartialHomeomorph.symm y ∉ (fermatChart i).source := fun h => hy ⟨hyB,h⟩
    have hn : B.point y ∉ tsupport (P.weight i) := by
      rw [← B.symm_coe hyB]
      exact fun h => he' (P.subordinate i h)
    simp [pairingWeight,image_eq_zero_of_notMem_tsupport hn]
  simp_rw [hi]
  rw [← integral_finsetSum _ (fun i _ => hI i)]
  apply integral_congr_ae
  refine .of_forall fun y => ?_
  by_cases hy : y ∈ B.target
  · have hsum : ∑ i, pairingWeight P B i y = (1:ℂ) := by
      change (∑ i, ((P.weight i (B.point y) : ℝ) : ℂ)) = _
      rw [← Complex.ofReal_sum, ← B.symm_coe hy,P.sum_one,Complex.ofReal_one]
    simp only [F,← Finset.sum_mul,hsum,one_mul]
  · simp [F,image_eq_zero_of_notMem_tsupport (fun h => hy (ht h))]

end
end OMA.FermatFourfold.Pham.KoppelmanOff
