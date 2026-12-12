import HodgeFermatResidueTube
import Mathlib.Analysis.Calculus.DifferentialForm.Basic

/-! # Holomorphicity and local closedness of the projective Fermat integrand

In each of the six coordinate charts use the section whose distinguished
coordinate is −1. The cofactor sign varies with the chart. On the complement
the local expression is a holomorphic top form. Its exterior derivative
vanishes also when the complex-valued form is viewed as a real differential form.
-/

namespace OMA.FermatFourfold.Pham
noncomputable section

abbrev ChartVector := Fin 5 → ℂ

private def chartVolume : ChartVector [⋀^Fin 5]→L[ℂ] ℂ := by
  have hc : Continuous (Matrix.det : Matrix (Fin 5) (Fin 5) ℂ → ℂ) := by fun_prop
  exact { Matrix.detRowAlternating with cont := hc }

private def chartCubic (y : ChartVector) : ℂ := (∑ j, y j ^ 3) - 1

def complementChart (i : Fin 6) (y : ChartVector) : Fin 6 → ℂ := i.insertNth (-1) y

def complementTangent (i : Fin 6) (v : ChartVector) : Fin 6 → ℂ := i.insertNth 0 v

theorem complementChart_value (i : Fin 6) (y : ChartVector) :
    fermatValue (complementChart i y) = (∑ j, y j ^ 3) - 1 := by
  unfold fermatValue complementChart
  rw [Fin.sum_univ_succAbove _ i]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  ring

private def chartFactor (i : Fin 6) (y : ChartVector) : ℂ := -(-1) ^ i.val / chartCubic y ^ 2

/-- Chart representative of the ambient double-pole form. -/
def chartDoublePole (i : Fin 6) (y : ChartVector) : ChartVector [⋀^Fin 5]→L[ℂ] ℂ :=
  chartFactor i y • chartVolume

theorem chartDoublePole_realizes (i : Fin 6) (y : ChartVector) (v : Fin 5 → ChartVector) :
    chartDoublePole i y v = doublePole (complementChart i y) (fun j => complementTangent i (v j)) := by
  let A : Matrix (Fin 6) (Fin 6) ℂ :=
    Matrix.vecCons (complementChart i y) (fun j => complementTangent i (v j))
  have hm : A.submatrix (0 : Fin 6).succAbove i.succAbove = v := by
    ext j k
    rw [Fin.succAbove_zero]
    change (complementTangent i (v j)) (i.succAbove k) = _
    simp [complementTangent]
  have hz : A 0 i = -1 := by change complementChart i y i = _; simp [complementChart]
  have hv (j : Fin 5) : A j.succ i = 0 := by change complementTangent i (v j) i = _; simp [complementTangent]
  rw [doublePole, complementChart_value]
  change chartFactor i y * Matrix.det v = A.det / _
  rw [Matrix.det_succ_column A i, Fin.sum_univ_succ, hm]
  simp only [hz, hv, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
  simp [chartFactor, chartCubic]
  ring

private theorem chartFactor_contDiffAt (i : Fin 6) (y : ChartVector)
    (hy : fermatValue (complementChart i y) ≠ 0) : ContDiffAt ℂ ⊤ (chartFactor i) y := by
  have h : chartCubic y ≠ 0 := by simpa only [complementChart_value, chartCubic] using hy
  have hd : ContDiff ℂ ⊤ chartCubic := by unfold chartCubic; fun_prop
  exact contDiffAt_const.div (hd.contDiffAt.pow 2) (pow_ne_zero _ h)

/-- The double-pole form is holomorphic to all orders on each projective complement chart. -/
theorem chartDoublePole_contDiffAt (i : Fin 6) (y : ChartVector)
    (hy : fermatValue (complementChart i y) ≠ 0) : ContDiffAt ℂ ⊤ (chartDoublePole i) y :=
  (chartFactor_contDiffAt i y hy).smul contDiffAt_const

theorem chartDoublePole_closed_complex (i : Fin 6) (y : ChartVector) :
    extDeriv (chartDoublePole i) y = 0 := by
  ext v
  apply (extDeriv (chartDoublePole i) y).toAlternatingMap.map_linearDependent
  intro hv
  have hd := hv.fintype_card_le_finrank
  simp at hd

/-- On each complement chart, the real exterior derivative of this complex-valued form
vanishes, as required for integration over real oriented tubes. -/
theorem chartDoublePole_closed_real (i : Fin 6) (y : ChartVector)
    (hy : fermatValue (complementChart i y) ≠ 0) :
    extDeriv (fun x => (chartDoublePole i x).restrictScalars ℝ) y = 0 := by
  have hc := (chartDoublePole_contDiffAt i y hy).differentiableAt (by simp)
  let L : (ChartVector [⋀^Fin 5]→L[ℂ] ℂ) →L[ℝ] (ChartVector [⋀^Fin 5]→L[ℝ] ℂ) :=
    (ContinuousAlternatingMap.restrictScalarsLI ℝ).toContinuousLinearMap
  have hr : DifferentiableAt ℝ (fun x => (chartDoublePole i x).restrictScalars ℝ) y :=
    L.differentiableAt.comp y (hc.restrictScalars ℝ)
  apply ContinuousAlternatingMap.ext
  intro v
  have hc0 := congrArg (fun A : ChartVector [⋀^Fin 6]→L[ℂ] ℂ => A v) (chartDoublePole_closed_complex i y)
  change extDeriv (chartDoublePole i) y v = 0 at hc0
  rw [extDeriv_apply hc] at hc0
  rw [extDeriv_apply hr]
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) hc0
  have hd : DifferentiableAt ℂ (fun x => chartDoublePole i x (j.removeNth v)) y :=
    ((chartFactor_contDiffAt i y hy).differentiableAt (by simp)).mul_const (chartVolume (j.removeNth v))
  simp only [ContinuousAlternatingMap.coe_restrictScalars]
  rw [(hd.hasFDerivAt.restrictScalars ℝ).fderiv]
  rfl

end
end OMA.FermatFourfold.Pham
