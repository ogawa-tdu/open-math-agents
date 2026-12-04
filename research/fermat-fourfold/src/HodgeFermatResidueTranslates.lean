import HodgeFermatResiduePeriod
import HodgeFermatBettiEigencharacter
import HodgeFermatPeriodAction

/-! # The tube integral on all 32 translated Pham cycles -/
namespace OMA.FermatFourfold.Pham
open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles OMA.HolomorphicSurface OMA.SegreChains MeasureTheory
noncomputable section

set_option maxRecDepth 4096

def matrixAction (j : Monomial) : HSpace 5 →L[ℝ] HSpace 5 :=
  (show HSpace 5 →ₗ[ℂ] HSpace 5 from
    { toFun := translate j
      map_add' := by intro x y; funext i; simp [translate,mul_add]
      map_smul' := by intro x y; funext i; simp [translate,mul_left_comm] }
    ).toContinuousLinearMap.restrictScalars ℝ

private theorem read_translated (j : Monomial) (p : HSpace 5) (i : Fin 5) :
    readCoord i (matrixAction j p) = unitWeight j i.castSucc * readCoord i p := by
  have last : unitWeight j (Fin.last 5) = 1 := by simp [unitWeight,binaryExponent]
  change -((unitWeight j i.castSucc * star (unitWeight j (Fin.last 5))) * _) /
    ((unitWeight j (Fin.last 5) * star (unitWeight j (Fin.last 5))) * _) = _
  simp only [last,star_one,mul_one,one_mul,readCoord]
  ring

private theorem form_translated (j : Monomial) (p : lastChart) (v : Fin 4 → HSpace 5) :
    linearPullback (matrixAction j) affineForm p.val v = monomialValue j * affineForm p.val v := by
  let A := matrixAction j
  let B : Matrix (Fin 5) (Fin 5) ℂ := Matrix.vecCons (chartCoordinates p.val) (chartVelocities p.val v)
  have hv (i : Fin 5) (w : HSpace 5) :
      fderiv ℝ (readCoord i) (A p.val) (A w) = unitWeight j i.castSucc * fderiv ℝ (readCoord i) p.val w := by
    let C : ℂ →L[ℝ] ℂ := unitWeight j i.castSucc • ContinuousLinearMap.id ℝ ℂ
    have ht : readCoord i ∘ A = C ∘ readCoord i := funext fun p => read_translated j p i
    have h' := chart_diagonal_ne (translateChart j p)
    have ha := (readCoord_differentiableAt i (A p.val) h').hasFDerivAt.comp p.val A.hasFDerivAt
    have hb := C.hasFDerivAt.comp p.val (readCoord_differentiableAt i p.val (chart_diagonal_ne p)).hasFDerivAt
    rw [ht] at ha
    exact congrArg (fun L : HSpace 5 →L[ℝ] ℂ => L w) (ha.fderiv.symm.trans hb.fderiv)
  have frame : Matrix.vecCons (fun i => readCoord i (A p.val))
      (fun k i => fderiv ℝ (readCoord i) (A p.val) (A (v k))) =
      Matrix.of (fun k i => unitWeight j i.castSucc * B k i) := by
    funext k i
    cases k using Fin.cases with
    | zero => exact read_translated j p.val i
    | succ k => exact hv i (v k)
  change affineForm (A p.val) (fun k => A (v k)) = _
  rw [affineForm_apply,frame,Matrix.det_mul_row]
  have hc : (∏ i : Fin 5, unitWeight j i.castSucc) = monomialValue j := by
    simp only [Fin.prod_univ_succ]
    change _ * (_ * (_ * (_ * (_ * 1)))) = _ * (_ * (_ * (_ * _)))
    rw [mul_one]
    rfl
  rw [hc,affineForm_apply]
  rfl

private theorem image_smooth (j : Monomial) {σ : Simplex 4 (HSpace 5)} (h : IsSmoothSimplex σ) :
    IsSmoothSimplex ((ambientTranslate j).comp σ) := by
  obtain ⟨f,hf,he⟩ := h
  exact ⟨matrixAction j ∘ f,fun r => (matrixAction j).contDiff.comp (hf r),fun t => congrArg (matrixAction j) (he t)⟩

theorem translatedCycle_smooth (j : Monomial) : IsSmoothChain (translatedCycle j).val := by
  rw [translatedCycle_val,chain,map_sum]
  apply (smoothChains 5 4).sum_mem
  intro s _ σ hσ
  rw [pushAlong_single] at hσ
  by_cases he : (ambientTranslate j).comp (chamber s) = σ
  · exact he ▸ image_smooth j (chamber_smooth s)
  · simp [he] at hσ

/-- Integration on a smooth chain commutes with every binary diagonal
coordinate translation, including for chains that meet the hyperplane at infinity. -/
theorem period_translate (j : Monomial) (ω : AmbientForm (HSpace 5) 4)
    (c : Chain 4 (HSpace 5)) (hs : IsSmoothChain c) :
    period ω (pushAlong (ambientTranslate j) 4 c) = period (linearPullback (matrixAction j) ω) c := by
  classical
  have hc : (∑ s ∈ c.support, Finsupp.single s (c s)) = c := Finsupp.sum_single _
  rw [← periodLinear_apply,← periodLinear_apply,← hc,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro s h
  rw [pushAlong_single]
  change periodLinear ω (Finsupp.single (linearImageSimplex (matrixAction j) s) (c s)) = _
  simp only [periodLinear,Finsupp.linearCombination_single,
    simplexPeriod_linear_image _ _ (hs s (Finsupp.mem_support_iff.mp h))]

/-- A period on a supported smooth chain scales by the character of the form
on that support. -/
theorem period_of_character_on {X : Set (HSpace 5)} (ω η : AmbientForm (HSpace 5) 4) (μ : ℂ)
    (he : ∀ x ∈ X, ∀ v, η x v = μ * ω x v) (c : Chain 4 (HSpace 5))
    (hs : IsSmoothChain c) (hX : ChainIn X c) : period η c = μ * period ω c := by
  change (∑ s ∈ c.support, (c s : ℂ) * simplexPeriod η s) = μ * ∑ s ∈ c.support, (c s : ℂ) * simplexPeriod ω s
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s h
  have hn := Finsupp.mem_support_iff.mp h
  have hv : simplexPeriod η s = μ * simplexPeriod ω s := by
    unfold simplexPeriod
    rw [← integral_const_mul]
    apply setIntegral_congr_fun affine_compact.measurableSet
    intro t ht
    exact he _ (extension_mapsTo (hs s hn) (hX s hn) ht) _
  rw [hv,mul_left_comm]

theorem translated_affinePeriod (j : Monomial) :
    period affineForm (translatedCycle j).val = monomialValue j * period affineForm cycle.val := by
  rw [translatedCycle_val]
  change period affineForm (pushAlong (ambientTranslate j) 4 cycle.val) = _
  rw [period_translate j _ _ cycle_smooth]
  exact period_of_character_on (X := lastChart) _ _ _ (fun p hp => form_translated j ⟨p,hp⟩)
    cycle.val cycle_smooth (fun s hs t => ⟨cycle.property.1 s hs t,cycle_affine s hs t⟩)

theorem translated_tubePeriod (R : ℝ) (hr : 0 < R) (hs : R ≤ 1/2) (j : Monomial) :
    tubePeriod R (translatedCycle j).val = monomialValue j * tubePeriod R cycle.val := by
  rw [tubePeriod_eq R hr hs _ (translatedCycle_smooth j)
    (fun σ hσ t => ⟨(translatedCycle j).property.1 σ hσ t,translatedCycle_affine j σ hσ t⟩),
    translated_affinePeriod,(cycle_tubePeriod R hr hs).1]
  ring

end
end OMA.FermatFourfold.Pham
