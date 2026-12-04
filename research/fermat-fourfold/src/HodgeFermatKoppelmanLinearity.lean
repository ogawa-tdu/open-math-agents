import HodgeFermatKoppelmanIntrinsic

/-! Complex linearity of the projective integral on top-degree forms. -/
namespace OMA.FermatFourfold.Pham.KoppelmanOff
open ResidueCharts Martinelli MeasureTheory Set
noncomputable section

def ProjectiveTopForm.linearCombination (c d : ℂ) (f g : ProjectiveTopForm) : ProjectiveTopForm where
  coeff A a := c * f.coeff A a + d * g.coeff A a
  regular A := (contDiffOn_const.mul (f.regular A)).add (contDiffOn_const.mul (g.regular A))
  overlap A B a ha := by rw [f.overlap A B a ha,g.overlap A B a ha]; ring

private theorem sourcePrimitive_linear (A B : ProjectiveChart) {y : V} (hy : y ∈ B.target)
    {f g : V → ℂ} (c d : ℂ) (hf : Continuous f) (hk : HasCompactSupport f)
    (ht : tsupport f ⊆ A.target) (hg : Continuous g) (hl : HasCompactSupport g)
    (hu : tsupport g ⊆ A.target) :
    sourcePrimitive A B (fun a => c * f a + d * g a) y =
      c • sourcePrimitive A B f y + d • sourcePrimitive A B g y := by
  let h (a : V) := c * f a + d * g a
  have hs : tsupport h ⊆ tsupport f ∪ tsupport g :=
    (tsupport_add _ _).trans (union_subset_union (closure_mono (Function.support_mul_subset_right _ _))
      (closure_mono (Function.support_mul_subset_right _ _)))
  have hi₁ := sourceForm_integrable A B hy hf hk ht
  have hi₂ := sourceForm_integrable A B hy hg hl hu
  have hi₃ := sourceForm_integrable A B (g := h) hy
    ((continuous_const.mul hf).add (continuous_const.mul hg))
    ((hk.union hl).of_isClosed_subset (isClosed_tsupport _) hs) (hs.trans (union_subset ht hu))
  ext v
  let e := ContinuousAlternatingMap.apply ℝ V ℂ v
  have hf' : Integrable (fun a => f a * lerayChartForm A B a y v) := e.integrable_comp hi₁
  have hg' : Integrable (fun a => g a * lerayChartForm A B a y v) := e.integrable_comp hi₂
  change sourcePrimitive A B h y v = c * sourcePrimitive A B f y v + d * sourcePrimitive A B g y v
  rw [sourcePrimitive_eval _ _ _ _ hi₃,sourcePrimitive_eval _ _ _ _ hi₁,sourcePrimitive_eval _ _ _ _ hi₂]
  simp only [h,add_mul,mul_assoc,integral_add (hf'.const_mul c) (hg'.const_mul d),integral_const_mul]
  ring

/-- A complex linear combination of inputs gives the same combination of the
integrated forms, at every point of every target chart. -/
theorem globalPrimitive_linear (P : ChartPartition fermatChart) (c d : ℂ) (f g : ProjectiveTopForm)
    (B : ProjectiveChart) {y : V} (hy : y ∈ B.target) :
    (globalPrimitive P (ProjectiveTopForm.linearCombination c d f g)).chart B y =
      c • (globalPrimitive P f).chart B y + d • (globalPrimitive P g).chart B y := by
  have he (i : P.indices) : weightedTopCoeff P (ProjectiveTopForm.linearCombination c d f g) i =
      fun a => c * weightedTopCoeff P f i a + d * weightedTopCoeff P g i a := by
    funext a
    by_cases h : a ∈ i.val.target
    · simp only [weightedTopCoeff,indicator_of_mem h,ProjectiveTopForm.linearCombination]
      ring
    · simp [weightedTopCoeff,indicator_of_notMem h]
  have hl (i : P.indices) :
      sourcePrimitive i B (weightedTopCoeff P (ProjectiveTopForm.linearCombination c d f g) i) y =
      c • sourcePrimitive i B (weightedTopCoeff P f i) y + d • sourcePrimitive i B (weightedTopCoeff P g i) y := by
    obtain ⟨hf,hk,ht⟩ := weightedTopCoeff_spec P f i
    obtain ⟨hg,hk',ht'⟩ := weightedTopCoeff_spec P g i
    rw [he]
    exact sourcePrimitive_linear i B hy c d hf.continuous hk ht hg.continuous hk' ht'
  ext v
  simp only [globalPrimitive,ContinuousAlternatingMap.sum_apply,hl,ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply,smul_eq_mul,Finset.mul_sum,Finset.sum_add_distrib]

end
end OMA.FermatFourfold.Pham.KoppelmanOff
