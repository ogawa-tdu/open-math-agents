import HodgeFermatKoppelmanIntegralForms
import HodgeFermatMartinelliParametrix

/-! Global forms on the Fermat cubic expressed in its projective graph atlas.
The finite source integral gives a single compatible family in the target. -/
namespace OMA.FermatFourfold.Pham.KoppelmanOff
open ResidueCharts Martinelli MeasureTheory Set
open scoped Topology
noncomputable section

/-- Coefficients in the antiholomorphic volume frame of every chart. -/
structure ProjectiveTopForm where
  coeff : ProjectiveChart → V → ℂ
  regular : ∀ A, ContDiffOn ℝ 1 (coeff A) A.target
  overlap : ∀ A B (y : V), y ∈ (A.transition B).source →
    coeff A y = coeff B (A.transition B y) * A.antiMultiplier B y

/-- Alternating three-forms that agree under pullback on the cubic. -/
structure ProjectiveThreeForm where
  chart : ProjectiveChart → V → TargetThree
  overlap : ∀ B C (y : V), y ∈ (B.transition C).source →
    B.pullThree C (chart C) y = chart B y
  antiSlot : ∀ B (y : V), y ∈ B.target → ∀ (v : Fin 3 → V) (i : Fin 3) (c : ℂ),
    chart B y (Function.update v i (c • v i)) = star c * chart B y v

variable (P : ChartPartition fermatChart) (f : ProjectiveTopForm)

/-- Localized input extended by zero in the source coordinates. -/
def weightedTopCoeff (i : P.indices) : V → ℂ :=
  (i.val.target).indicator (fun a => P.chartWeight i a * f.coeff i a)

theorem weightedTopCoeff_spec (i : P.indices) :
    ContDiff ℝ 1 (weightedTopCoeff P f i) ∧ HasCompactSupport (weightedTopCoeff P f i) ∧
    tsupport (weightedTopCoeff P f i) ⊆ i.val.target := by
  obtain ⟨hw,hc,ht⟩ := chartWeight_spec P i
  obtain ⟨h₁,h₂,h₃⟩ := chartTest_zeroExtension i.val.hol.1 hc ht
    (hw.contDiffOn.mul (f.regular i)) (fun a _ ha => by
      rw [image_eq_zero_of_notMem_tsupport ha, zero_mul])
  exact ⟨h₁,h₂,h₃.trans ht⟩

/-- Source integration of the two-point Hefer–Leray kernel on the cubic. -/
def globalPrimitive : ProjectiveThreeForm where
  chart B y := ∑ i : P.indices, sourcePrimitive i B (weightedTopCoeff P f i) y
  overlap B C y hy := by
    ext v
    change (∑ i : P.indices, sourcePrimitive i C (weightedTopCoeff P f i) (B.transition C y))
      (fun j => fderiv ℝ (B.transition C) y (v j)) =
      (∑ i : P.indices, sourcePrimitive i B (weightedTopCoeff P f i) y) v
    simp only [ContinuousAlternatingMap.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    obtain ⟨hc,hs,ht⟩ := weightedTopCoeff_spec P f i
    exact congrArg (fun ω : TargetThree => ω v) (sourcePrimitive_overlap i B C hc.continuous hs ht hy)
  antiSlot B y hy v j c := by
    simp only [ContinuousAlternatingMap.sum_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    obtain ⟨hc,hs,ht⟩ := weightedTopCoeff_spec P f i
    exact sourcePrimitive_antiSlot i B hc.continuous hs ht hy v j c

end
end OMA.FermatFourfold.Pham.KoppelmanOff
