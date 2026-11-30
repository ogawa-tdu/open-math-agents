import HodgeFermatSymmetry
import HodgeSurfacePeriods

/-! # Naturality of the official four-chain period under the Fermat rotation -/

namespace OMA.FermatFourfold

open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles OMA.HolomorphicSurface MeasureTheory

noncomputable section

/-- The ambient projector rotation is linear in the matrix entries. -/
def rotateAmbient : HSpace 5 →L[ℝ] HSpace 5 :=
  (show HSpace 5 →ₗ[ℂ] HSpace 5 from
    { toFun := rotateProjector
      map_add' := by intro x y; funext i; simp [rotateProjector, mul_add]
      map_smul' := by intro c x; funext i; simp [rotateProjector, mul_left_comm] }
  ).toContinuousLinearMap.restrictScalars ℝ

/-- Pullback of an ambient form by a continuous real-linear map of projector spaces. -/
def linearPullback {m n k : ℕ} (A : HSpace m →L[ℝ] HSpace n) (ω : AmbientForm (HSpace n) k) :
    AmbientForm (HSpace m) k := fun x => (ω (A x)).compContinuousLinearMap A

def linearImageSimplex {m n k : ℕ} (A : HSpace m →L[ℝ] HSpace n)
    (s : Simplex k (HSpace m)) : Simplex k (HSpace n) := ⟨A ∘ s, A.continuous.comp s.continuous⟩

private theorem measurable_affineSimplex (k : ℕ) :
    MeasurableSet (OMA.S_wp_hodge_conjecture.stdSimplex k) := by
  have he : OMA.S_wp_hodge_conjecture.stdSimplex k =
      (⋂ i : Fin k, {x : Param k | 0 ≤ x i}) ∩ {x | ∑ i, x i ≤ 1} := by
    ext x
    simp [OMA.S_wp_hodge_conjecture.stdSimplex]
  rw [he]
  exact ((isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
    (isClosed_le (by fun_prop) continuous_const)).measurableSet

private theorem smooth_linear_image {m n : ℕ} (A : HSpace m →L[ℝ] HSpace n)
    {s : Simplex 4 (HSpace m)} (hs : IsSmoothSimplex s) : IsSmoothSimplex (linearImageSimplex A s) := by
  obtain ⟨f, df, hf⟩ := hs
  exact ⟨A ∘ f, fun r => A.contDiff.comp (df r), fun b => congrArg A (hf b)⟩

/-- On the integration simplex, any chosen smooth extension of the image has the
same derivative as the composed extension. This includes the boundary faces. -/
theorem simplexPeriod_linear_image {m n : ℕ} (A : HSpace m →L[ℝ] HSpace n)
    (ω : AmbientForm (HSpace n) 4) {s : Simplex 4 (HSpace m)} (hs : IsSmoothSimplex s) :
    simplexPeriod ω (linearImageSimplex A s) = simplexPeriod (linearPullback A ω) s := by
  let s' := linearImageSimplex A s
  have hs' : IsSmoothSimplex s' := smooth_linear_image A hs
  let e := simplexExtension s
  let e' := simplexExtension s'
  have de : Differentiable ℝ e := by
    simpa only [e, simplexExtension, dif_pos hs] using (hs.choose_spec.1 1).differentiable (by simp)
  have de' : Differentiable ℝ e' := by
    simpa only [e', simplexExtension, dif_pos hs'] using (hs'.choose_spec.1 1).differentiable (by simp)
  have eqOn : Set.EqOn e' (A ∘ e) (OMA.S_wp_hodge_conjecture.stdSimplex 4) := by
    intro t ht
    obtain ⟨b,rfl⟩ := affineSimplex_barycentric ht
    simp only [e', e, Function.comp_apply, simplexExtension_agrees hs', simplexExtension_agrees hs]
    rfl
  apply setIntegral_congr_fun (measurable_affineSimplex 4)
  intro t ht
  have hd := ((A.hasFDerivAt.comp t (de t).hasFDerivAt).hasFDerivWithinAt.congr
    eqOn (eqOn ht)).fderivWithin (uniqueDiffOn_simplex t ht)
  rw [(de' t).fderivWithin (uniqueDiffOn_simplex t ht)] at hd
  change ω (e' t) (fun i => fderiv ℝ e' t (Pi.single i (1 : ℝ))) =
    (ω (A (e t))) (fun i => A (fderiv ℝ e t (Pi.single i (1 : ℝ))))
  rw [eqOn ht, hd]
  rfl

/-- A smooth chain supported in the cubic still has smooth simplices after rotation. -/
theorem isSmoothChain_move_rotate (c : Chain 4 (HSpace 5))
    (hs : IsSmoothChain c) (hX : ChainIn cubic c) : IsSmoothChain (moveChain rotateCubic 4 c) := by
  classical
  have he : (∑ s ∈ c.support, Finsupp.single s (c s)) = c := Finsupp.sum_single _
  change moveChain rotateCubic 4 c ∈ smoothChains 5 4
  rw [← he, map_sum]
  apply (smoothChains 5 4).sum_mem
  intro s h
  have hn := Finsupp.mem_support_iff.mp h
  rw [moveChain_single_on _ _ (hX s hn)]
  change IsSmoothChain (Finsupp.single (linearImageSimplex rotateAmbient s) (c s))
  intro u hu
  by_cases heq : linearImageSimplex rotateAmbient s = u
  · subst u
    exact smooth_linear_image _ (hs s hn)
  · simp [heq] at hu

/-- The official period of the pushforward on a smooth chain supported in the cubic. -/
theorem period_rotate (ω : AmbientForm (HSpace 5) 4) (c : Chain 4 (HSpace 5))
    (hs : IsSmoothChain c) (hX : ChainIn cubic c) :
    period ω (moveChain rotateCubic 4 c) = period (linearPullback rotateAmbient ω) c := by
  classical
  have he : (∑ s ∈ c.support, Finsupp.single s (c s)) = c := Finsupp.sum_single _
  rw [← periodLinear_apply, ← periodLinear_apply, ← he, map_sum, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro s h
  have hn := Finsupp.mem_support_iff.mp h
  rw [moveChain_single_on _ _ (hX s hn)]
  change periodLinear ω (Finsupp.single (linearImageSimplex rotateAmbient s) (c s)) = _
  simp only [periodLinear, Finsupp.linearCombination_single, simplexPeriod_linear_image _ _ (hs s hn)]

/-- An ambient representative satisfying the eigenform equation along the cubic gives the
same eigenvalue on every supported smooth chain. -/
theorem period_rotate_of_eigenform (ω : AmbientForm (HSpace 5) 4) (μ : ℂ)
    (eigenform : Set.EqOn (linearPullback rotateAmbient ω) (μ • ω) cubic)
    (c : Chain 4 (HSpace 5)) (hs : IsSmoothChain c) (hX : ChainIn cubic c) :
    period ω (moveChain rotateCubic 4 c) = μ * period ω c := by
  rw [period_rotate ω c hs hX]
  change (∑ s ∈ c.support, (c s : ℂ) * simplexPeriod (linearPullback rotateAmbient ω) s) =
    μ * ∑ s ∈ c.support, (c s : ℂ) * simplexPeriod ω s
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s h
  have hn := Finsupp.mem_support_iff.mp h
  have hper : simplexPeriod (linearPullback rotateAmbient ω) s = μ * simplexPeriod ω s := by
    unfold simplexPeriod
    rw [← integral_const_mul]
    apply setIntegral_congr_fun (measurable_affineSimplex 4)
    intro t ht
    simp only [eigenform (extension_mapsTo (hs s hn) (hX s hn) ht)]
    rfl
  rw [hper, mul_left_comm]

end

end OMA.FermatFourfold
