import HodgeFermatResiduePeriod
import HodgeFermatBettiEigencharacter
import HodgeFermatPeriodAction

/-! # The tube integral on all 32 translated Pham cycles -/
namespace OMA.FermatFourfold.Pham
open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles OMA.HolomorphicSurface OMA.SegreChains MeasureTheory
noncomputable section

set_option maxRecDepth 4096

private def matrixAction (j : Monomial) : HSpace 5 →L[ℝ] HSpace 5 :=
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

theorem translated_affinePeriod (j : Monomial) :
    period affineForm (translatedCycle j).val = monomialValue j * period affineForm cycle.val := by
  rw [translatedCycle_val,← periodLinear_apply,← periodLinear_apply]
  change periodLinear affineForm (pushAlong _ 4 chain) = monomialValue j * periodLinear affineForm chain
  rw [chain,map_sum,map_sum,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [pushAlong_single]
  have he : simplexPeriod affineForm ((ambientTranslate j).comp (chamber s)) =
      monomialValue j * simplexPeriod affineForm (chamber s) := by
    change simplexPeriod affineForm (linearImageSimplex (matrixAction j) (chamber s)) = _
    rw [simplexPeriod_linear_image _ _ (chamber_smooth s),simplexPeriod,simplexPeriod,← integral_const_mul]
    apply setIntegral_congr_fun affine_compact.measurableSet
    intro t ht
    have hp := extension_mapsTo (chamber_smooth s) (fun b => (show chamber s b ∈ lastChart from
      ⟨chamber_mem_cubic s b,chamber_affine s b⟩)) ht
    exact form_translated j ⟨_,hp⟩ _
  simp only [periodLinear,Finsupp.linearCombination_single,he,Rat.smul_def]
  ring

theorem translated_tubePeriod (R : ℝ) (hr : 0 < R) (hs : R ≤ 1/2) (j : Monomial) :
    tubePeriod R (translatedCycle j).val = monomialValue j * tubePeriod R cycle.val := by
  rw [tubePeriod_eq R hr hs _ (translatedCycle_smooth j)
    (fun σ hσ t => ⟨(translatedCycle j).property.1 σ hσ t,translatedCycle_affine j σ hσ t⟩),
    translated_affinePeriod,(cycle_tubePeriod R hr hs).1]
  ring

end
end OMA.FermatFourfold.Pham
