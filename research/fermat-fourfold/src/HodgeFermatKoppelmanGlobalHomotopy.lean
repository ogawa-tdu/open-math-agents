import HodgeFermatKoppelmanSourcePairing
import HodgeFermatKoppelmanMixedFubini

/-! The weak Dolbeault equation for the actual source-integrated global form.
Tests and the resulting top coefficient are both taken in the target chart. -/
namespace OMA.FermatFourfold.Pham.KoppelmanOff
open ResidueCharts Martinelli MeasureTheory Set
open scoped Topology
noncomputable section
set_option maxRecDepth 4096

def IsWeakPrimitive (u : ProjectiveThreeForm) (f : ProjectiveTopForm) : Prop :=
  ∀ (B : ProjectiveChart) (φ : V → ℂ), ContDiff ℝ 1 φ → HasCompactSupport φ →
    tsupport φ ⊆ B.target →
    -(∑ j, ∫ y : V, u.chart B y (fluxTriple (ContinuousLinearEquiv.refl ℂ V) j) *
      wirtinger φ y j) = ∫ y : V, f.coeff B y * φ y

private theorem targetPairing_eq (A B : ProjectiveChart) (j : Fin 4) {g φ : V → ℂ}
    (hg : Continuous g) (hs : HasCompactSupport g) (ht : tsupport g ⊆ A.target)
    (hφ : tsupport φ ⊆ B.target) (y : V) :
    -(sourcePrimitive A B g y (fluxTriple (ContinuousLinearEquiv.refl ℂ V) j) * wirtinger φ y j) =
    (1/(Real.pi : ℂ)^4) * ((∫ a : V, g a *
      lerayChartForm A B a y (fluxTriple (ContinuousLinearEquiv.refl ℂ V) j)) * wirtinger φ y j) := by
  by_cases hy : y ∈ B.target
  · rw [sourcePrimitive_eval _ _ _ _ (sourceForm_integrable A B hy hg hs ht)]
    ring
  · have hz : y ∉ tsupport φ := fun h => hy (hφ h)
    simp [wirtinger,fderiv_of_notMem_tsupport ℝ hz]

private theorem partition_homotopy (P : ChartPartition fermatChart) (f : ProjectiveTopForm)
    (B : ProjectiveChart) {φ : V → ℂ} (hφ : ContDiff ℝ 1 φ) (hs : HasCompactSupport φ)
    (ht : tsupport φ ⊆ B.target)
    (hint : ∀ (i : P.indices) (j : Fin 4), Integrable (fun y : V =>
      (∫ a : V, weightedTopCoeff P f i a * lerayChartForm i B a y
        (fluxTriple (ContinuousLinearEquiv.refl ℂ V) j)) * wirtinger φ y j))
    (hid : ∀ i : P.indices, (∑ j, ∫ y : V, (1/(Real.pi : ℂ)^4) *
      ((∫ a : V, weightedTopCoeff P f i a * lerayChartForm i B a y
        (fluxTriple (ContinuousLinearEquiv.refl ℂ V) j)) * wirtinger φ y j)) =
      ∫ a in (i.val.transition B).source, weightedTopCoeff P f i a *
        (fderiv ℂ (i.val.transition B) a).det * φ (i.val.transition B a)) :
    -(∑ j, ∫ y : V, (globalPrimitive P f).chart B y (fluxTriple (ContinuousLinearEquiv.refl ℂ V) j) *
      wirtinger φ y j) = ∫ y : V, f.coeff B y * φ y := by
  let t (i : P.indices) (j : Fin 4) (y : V) :=
    (1/(Real.pi : ℂ)^4) * ((∫ a : V, weightedTopCoeff P f i a * lerayChartForm i B a y
      (fluxTriple (ContinuousLinearEquiv.refl ℂ V) j)) * wirtinger φ y j)
  have hi (i : P.indices) (j : Fin 4) : Integrable (t i j) := (hint i j).const_mul _
  have he (j : Fin 4) (y : V) :
      -((globalPrimitive P f).chart B y (fluxTriple (ContinuousLinearEquiv.refl ℂ V) j) *
        wirtinger φ y j) = ∑ i : P.indices, t i j y := by
    simp only [globalPrimitive, ContinuousAlternatingMap.sum_apply, Finset.sum_mul, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    obtain ⟨hc,hk,hu⟩ := weightedTopCoeff_spec P f i
    exact targetPairing_eq i B j hc.continuous hk hu ht y
  rw [← Finset.sum_neg_distrib]
  simp_rw [← integral_neg,he, integral_finsetSum _ (fun i _ => hi i _)]
  rw [Finset.sum_comm]
  exact (Finset.sum_congr rfl (fun i _ => hid i)).trans (partition_source_pairing P f B φ hφ.continuous hs ht)

/-- For every chart partition, the global Bochner integral is a right
inverse to the top Dolbeault derivative in the sense of distributions. -/
theorem globalPrimitive_weak (P : ChartPartition fermatChart) (f : ProjectiveTopForm) :
    IsWeakPrimitive (globalPrimitive P f) f := by
  intro B φ hc hs ht
  apply partition_homotopy P f B hc hs ht
  · intro i j
    obtain ⟨hg,hk,hu⟩ := weightedTopCoeff_spec P f i
    exact lerayChart_mixed_pairing_integrable i B j hg.continuous hk hu hc hs ht
  · intro i
    obtain ⟨hg,hk,hu⟩ := weightedTopCoeff_spec P f i
    exact lerayChart_mixed_weak i B hg.continuous hk hu hc hs ht

end
end OMA.FermatFourfold.Pham.KoppelmanOff
