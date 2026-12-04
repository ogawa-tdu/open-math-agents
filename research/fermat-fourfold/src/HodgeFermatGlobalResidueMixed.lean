import HodgeFermatGlobalResidueCorrection

namespace OMA.FermatFourfold.Pham.GlobalResidue
open OMA.S_wp_hodge_conjecture OMA.HolomorphicSurface
noncomputable section
set_option maxRecDepth 4096
attribute [local irreducible] correctionNumerator holomorphicComponent correction

private def thirdWeight (z : V) := ∑ j, Complex.normSq (columnFactor j z)^6

private theorem thirdDenominator_projector (z : V) (hz : z ≠ 0) :
    thirdDenominator (projPt z) = thirdWeight z * mass z ^ 3 := by
  have tr : (∑ i, projPt z (i,i)) = 1 := by
    simp only [projPt,← Finset.sum_div,div_self (projPt_den_ne_zero hz)]
  simp only [thirdDenominator,tr,sub_self,map_zero,add_zero,column_projector,mass_smul,mul_pow,
    ← pow_mul,thirdWeight,Finset.sum_mul]

theorem correction_projector (z : V) (hz : z ≠ 0) (v : Fin 4 → V) :
    correction (projPt z) (fun j => fderiv ℝ (@projPt 5) z (v j)) = holomorphicComponent z v := by
  have he (j : Fin 6) :
      (correctionNumerator (column j (projPt z))).compContinuousLinearMap (column j)
        (fun k => fderiv ℝ (@projPt 5) z (v k)) =
        (Complex.normSq (columnFactor j z) : ℂ)^6 * correctionNumerator z v := by
    rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,column_projector]
    change correctionNumerator (columnFactor j z • z) (fun k => column j (fderiv ℝ (@projPt 5) z (v k))) =
      (Complex.normSq (columnFactor j z) : ℂ)^6 * correctionNumerator z v
    simp only [column_projector_derivative _ _ hz,correctionNumerator_lift]
  have hd := thirdDenominator_pos (projPt z)
  rw [thirdDenominator_projector _ hz] at hd
  have ht : thirdWeight z ≠ 0 := left_ne_zero_of_mul hd.ne'
  have htc : (thirdWeight z : ℂ) ≠ 0 := by exact_mod_cast ht
  have hm : (mass z : ℂ) ≠ 0 := by exact_mod_cast mt (mass_eq_zero_iff z).mp hz
  simp only [correction,holomorphicComponent,ContinuousAlternatingMap.smul_apply,smul_eq_mul,
    ContinuousAlternatingMap.sum_apply,he,← Finset.sum_mul,thirdDenominator_projector _ hz,
    Complex.ofReal_mul,Complex.ofReal_pow]
  have ht' : (∑ j, (Complex.normSq (columnFactor j z) : ℂ)^6) = (thirdWeight z : ℂ) := by
    unfold thirdWeight
    push_cast
    rfl
  rw [ht']
  field_simp

theorem correction_pullback {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : E → V}
    {u : E} (hu : g u ≠ 0) (hg : DifferentiableAt ℝ g u) (v : Fin 4 → E) :
    correction (projPt (g u)) (fun i => fderiv ℝ (fun t => projPt (g t)) u (v i)) =
      holomorphicComponent (g u) (fun i => fderiv ℝ g u (v i)) := by
  rw [show (fun t => projPt (g t)) = (@projPt 5) ∘ g from rfl,
    fderiv_comp u (differentiableAt_projPt hu) hg]
  exact correction_projector (g u) hu (fun i => fderiv ℝ g u (v i))

theorem correction_type {d : ℕ} {X : Set (HSpace 5)} {U : Set (HChartSpace d)}
    {g : HChartSpace d → V} (hg : HolLiftInto X U g) {u : HChartSpace d} (hu : u ∈ U)
    (a : ℂ) (v : Fin 4 → HChartSpace d) :
    let D := fderiv ℝ (fun t => projPt (g t)) u
    correction (projPt (g u)) (fun j => D (a • v j)) =
      a^4 * correction (projPt (g u)) (fun j => D (v j)) := by
  have hc := (hg.2.1 u hu).differentiableAt (hg.1.mem_nhds hu)
  dsimp only
  rw [correction_pullback (hg.2.2 u hu).1 (hc.restrictScalars ℝ),
    correction_pullback (hg.2.2 u hu).1 (hc.restrictScalars ℝ),
    (hc.hasFDerivAt.restrictScalars ℝ).fderiv]
  change holomorphicComponent (g u) (fun j => fderiv ℂ g u (a • v j)) =
    a^4 * holomorphicComponent (g u) (fun j => fderiv ℂ g u (v j))
  simp only [map_smul,holomorphicComponent_type]

/-- The sum of the two coefficient forms is realized by one smooth ambient
four-form on the official projector model. -/
theorem mixed_pullback {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : E → V}
    {u : E} (hu : g u ≠ 0) (hg : DifferentiableAt ℝ g u) (v : Fin 4 → E) :
    mixed (projPt (g u)) (fun i => fderiv ℝ (fun t => projPt (g t)) u (v i)) =
      homogeneous (g u) (fun i => fderiv ℝ g u (v i)) +
        holomorphicComponent (g u) (fun i => fderiv ℝ g u (v i)) := by
  simp only [mixed,Pi.add_apply,ContinuousAlternatingMap.add_apply,
    form_pullback hu hg,correction_pullback hu hg]

end
end OMA.FermatFourfold.Pham.GlobalResidue
