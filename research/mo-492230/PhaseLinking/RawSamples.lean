import PhaseLinking.ObservedScore
import PhaseLinking.GaussianCoordinates
import PhaseLinking.TriangleEdges

/-! Reindexing the independent real and imaginary observations as three isotropic rows. -/

namespace PhaseLinking

open MeasureTheory ProbabilityTheory Set
open scoped ComplexConjugate

noncomputable section

private abbrev HalfLaw := gaussianReal 0 (1 / 2)

private def currySamples (n m : ℕ) :
    Observations n m ≃ᵐ (Fin n → Fin m → Fin 2 → ℝ) where
  toFun z i k a := z (i,k,a)
  invFun f p := f p.1 p.2.1 p.2.2
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := by
    change Measurable (fun (z : Observations n m) i k a => z (i,k,a))
    fun_prop
  measurable_invFun := by
    change Measurable (fun (f : Fin n → Fin m → Fin 2 → ℝ) (p : Fin n × Fin m × Fin 2) =>
      f p.1 p.2.1 p.2.2)
    fun_prop

private theorem curry_measure (n m : ℕ) :
    MeasurePreserving (currySamples n m) (noiseLaw n m)
      (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin m =>
        Measure.pi fun _ : Fin 2 => HalfLaw) := by
  apply MeasurePreserving.symm (currySamples n m).symm
  refine ⟨(currySamples n m).symm.measurable, ?_⟩
  apply (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply (currySamples n m).symm.measurable (.univ_pi hs)]
  have hset : (currySamples n m).symm ⁻¹' (univ.pi s) =
      univ.pi (fun i => univ.pi (fun k => univ.pi (fun a => s (i,k,a)))) := by
    ext f
    simp [currySamples, Set.mem_pi, Prod.forall]
  rw [hset, Measure.pi_pi]
  simp_rw [Measure.pi_pi]
  simp [Fintype.prod_prod_type, HalfLaw]

private theorem complex_measPreserving :
    MeasurePreserving (fun a : Fin 2 → ℝ => (⟨a 0, a 1⟩ : ℂ))
      (Measure.pi fun _ => gaussianReal 0 1) (stdGaussian ℂ) := by
  have hm : Measurable (fun a : Fin 2 → ℝ => (a 0, a 1)) := by fun_prop
  refine ⟨?_, ?_⟩
  · simpa only [Function.comp_def, Complex.measurableEquivRealProd_symm_apply] using
      Complex.measurableEquivRealProd.symm.measurable.comp hm
  rw [stdGaussian_eq_map_pi_orthonormalBasis Complex.orthonormalBasisOneI]
  congr 1
  funext a
  simp [Fin.sum_univ_two, Complex.coe_orthonormalBasisOneI, Complex.real_smul]
  apply Complex.ext <;> simp

private def standardizedComponent (a : Fin 2 → ℝ) : ℂ :=
  (Real.sqrt 2 : ℂ) * ⟨a 0, a 1⟩

private theorem component_measure : MeasurePreserving standardizedComponent
    (Measure.pi fun _ => HalfLaw) (stdGaussian ℂ) := by
  have hscale : MeasurePreserving (fun u : ℝ => Real.sqrt 2 * u) HalfLaw (gaussianReal 0 1) := by
    refine ⟨by fun_prop, ?_⟩
    rw [gaussianReal_map_const_mul]
    norm_num
    congr 1
    apply NNReal.eq
    norm_num
  have hc := complex_measPreserving.comp (measurePreserving_pi _ _ (fun _ : Fin 2 => hscale))
  convert hc using 1
  funext a
  apply Complex.ext <;> simp [Function.comp, standardizedComponent, Complex.mul_re, Complex.mul_im]

/-- A `CN(0,1)` sample multiplied by `sqrt 2` has standard real and imaginary coordinates. -/
def standardizedSampleRow {n m : ℕ} (z : Observations n m) (i : Fin n) :
    EuclideanSpace ℂ (Fin m) :=
  WithLp.toLp 2 (fun k => (Real.sqrt 2 : ℂ) * observation z i k)

abbrev standardizedRow (z : Observations 3 2) (i : Fin 3) : TwoLookRow :=
  standardizedSampleRow z i

def rawToRows (z : Observations 3 2) : TwoLookRow × TwoLookRow × TwoLookRow :=
  (standardizedRow z 0, standardizedRow z 1, standardizedRow z 2)

theorem standardizedRows_preserves (n m : ℕ) :
    MeasurePreserving (fun z : Observations n m => standardizedSampleRow z) (noiseLaw n m)
      (Measure.pi fun _ : Fin n => stdGaussian (EuclideanSpace ℂ (Fin m))) := by
  let μ := stdGaussian (EuclideanSpace ℂ (Fin m))
  have hp : MeasurePreserving (WithLp.toLp 2 : (Fin m → ℂ) → EuclideanSpace ℂ (Fin m))
      (Measure.pi fun _ => stdGaussian ℂ) μ :=
    ⟨(MeasurableEquiv.toLp 2 _).measurable, stdComplexVec_eq_product⟩
  have hrow := hp.comp (measurePreserving_pi _ _ (fun _ : Fin m => component_measure))
  exact (measurePreserving_pi _ _ (fun _ : Fin n => hrow)).comp (curry_measure n m)

theorem rawThreeRows_preserves (m : ℕ) :
    MeasurePreserving (fun z : Observations 3 m =>
      (standardizedSampleRow z 0, standardizedSampleRow z 1, standardizedSampleRow z 2)) (noiseLaw 3 m)
      ((stdGaussian (EuclideanSpace ℂ (Fin m))).prod
        ((stdGaussian (EuclideanSpace ℂ (Fin m))).prod (stdGaussian (EuclideanSpace ℂ (Fin m))))) := by
  let μ := stdGaussian (EuclideanSpace ℂ (Fin m))
  have hall := standardizedRows_preserves 3 m
  have htail := ((MeasurePreserving.id μ).prod (measurePreserving_finTwoArrow μ)).comp
    (measurePreserving_piFinSuccAbove (fun _ : Fin 3 => μ) 0)
  exact htail.comp hall

theorem rawToRows_preserves :
    MeasurePreserving rawToRows (noiseLaw 3 2)
      (twoLookGaussian.prod (twoLookGaussian.prod twoLookGaussian)) :=
  rawThreeRows_preserves 2

theorem inner_standardizedSampleRow {n m : ℕ} (z : Observations n m) (i j : Fin n) :
    inner ℂ (standardizedSampleRow z j) (standardizedSampleRow z i) =
      (2 : ℂ) * gram z i j := by
  have hs : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  simp only [PiLp.inner_apply, standardizedSampleRow, RCLike.inner_apply',
    gram, Finset.mul_sum, map_mul, Complex.conj_ofReal]
  apply Finset.sum_congr rfl
  intro k _
  linear_combination (observation z i k * conj (observation z j k)) * hs

theorem twoLookCovariance_raw (z : Observations 3 2) (i j : Fin 3) :
    twoLookCovariance (standardizedRow z i) (standardizedRow z j) = (1/2 : ℂ) * gram z i j := by
  rw [twoLookCovariance_eq_sample]
  have hs : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  simp [standardizedRow, standardizedSampleRow, gram, hs]

theorem twoLookScore_raw (z : Observations 3 2) :
    twoLookScore (rawToRows z).1 (rawToRows z).2.1 (rawToRows z).2.2 =
      optimizedScore (fun _ => 1) z := by
  rw [optimizedScore_triangle_eq, twoLookScore]
  have harg (a : ℂ) : ((1/2 : ℂ) * a).arg = a.arg := by
    rw [show (1 / 2 : ℂ) = ((1/2 : ℝ) : ℂ) by norm_num]
    exact Complex.arg_real_mul a (by norm_num : (0 : ℝ) < 1/2)
  simp only [rawToRows, twoLookCovariance_raw, trianglePhases, harg]

private theorem injective_rawToRows : Function.Injective rawToRows := by
  intro z w h
  have hrow (i : Fin 3) : standardizedRow z i = standardizedRow w i := by
    fin_cases i
    · exact congrArg Prod.fst h
    · exact congrArg (fun p => p.2.1) h
    · exact congrArg (fun p => p.2.2) h
  funext ⟨i,k,a⟩
  have hv := congrArg (fun x : TwoLookRow => x k) (hrow i)
  change (Real.sqrt 2 : ℂ) * observation z i k = (Real.sqrt 2 : ℂ) * observation w i k at hv
  have hs : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have hc := mul_left_cancel₀ hs hv
  fin_cases a
  · exact congrArg Complex.re hc
  · exact congrArg Complex.im hc

/-- Reindexing and rescaling preserve the entire law of the optimized score. -/
theorem raw_score_threshold_probability (t : ℝ) :
    (noiseLaw 3 2) {z | t ≤ optimizedScore (fun _ => 1) z} =
      (twoLookGaussian.prod (twoLookGaussian.prod twoLookGaussian))
        {p | t ≤ twoLookScore p.1 p.2.1 p.2.2} := by
  have he := rawToRows_preserves.measurable.measurableEmbedding injective_rawToRows
  rw [← rawToRows_preserves.map_eq, he.map_apply]
  apply congrArg
  ext z
  change (t ≤ optimizedScore (fun _ => 1) z) ↔
    t ≤ twoLookScore (rawToRows z).1 (rawToRows z).2.1 (rawToRows z).2.2
  rw [twoLookScore_raw]

end
end PhaseLinking
