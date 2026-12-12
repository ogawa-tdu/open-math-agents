import HodgeFermatKoppelmanDbar
import HodgeFermatKoppelmanLeray
import HodgeFermatKoppelmanOffDiagonal
import HodgeFermatKoppelmanLocalForms

/-! The top-input projective determinant in genuine cubic coordinates.
The evaluation variable is z, and the source point and its normal are fixed
throughout the target exterior derivative. -/
namespace OMA.FermatFourfold.Pham.KoppelmanOff
open OMA.S_wp_hodge_conjecture ResidueCharts ContinuousAlternatingMap Martinelli
noncomputable section

def targetForm (k : Fin 6) (w : Homogeneous) :=
  KoppelmanDbar.realize (fun p => polarizedKernel k w p.1 p.2)

def chartForm (A B : ProjectiveChart) (a y : V) : V [⋀^Fin 3]→L[ℝ] ℂ :=
  (targetForm A.pivot (A.lift a) (B.lift y)).compContinuousLinearMap (fderiv ℝ B.lift y)

theorem lift_smoothAt (B : ProjectiveChart) {y : V} (hy : y ∈ B.target) (r : ℕ) :
    ContDiffAt ℝ r B.lift y := by
  have hpt := (B.point_smoothOn r y hy).contDiffAt (B.hol.1.mem_nhds hy)
  have ev (i : Fin 6 × Fin 6) : ContDiffAt ℝ r (fun v => B.point v i) y :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 × Fin 6 => ℂ) i).contDiff.contDiffAt.comp y hpt
  apply contDiffAt_pi.mpr
  intro i
  have he : (fun v => B.lift v i) = fun v => normalized B.pivot (B.point v) i :=
    funext fun v => (B.normalized_lift v i).symm
  rw [he]
  change ContDiffAt ℝ r (fun u => B.point u (i,B.pivot) / B.point u (B.pivot,B.pivot)) y
  simp only [div_eq_mul_inv]
  exact (ev (i,B.pivot)).mul ((ev (B.pivot,B.pivot)).fun_inv (B.point_mem_source hy).1)

private theorem nonzero_polarization (A B : ProjectiveChart) {a y : V} (ha : a ∈ A.target)
    (hy : y ∈ B.target) (hne : A.point a ≠ B.point y) :
    polarizedGram (A.lift a) (B.lift y) (star (B.lift y)) ≠ 0 := by
  rw [polarizedGram_star]
  exact Complex.ofReal_ne_zero.mpr (KoppelmanGram.gram_pos (A.hol.2.2 a ha).1
    (B.hol.2.2 y hy).1 hne).ne'

theorem chartForm_diff (A B : ProjectiveChart) {a y : V} (ha : a ∈ A.target)
    (hy : y ∈ B.target) (hne : A.point a ≠ B.point y) : DifferentiableAt ℝ (chartForm A B a) y := by
  have hω : DifferentiableAt ℝ (targetForm A.pivot (A.lift a)) (B.lift y) :=
    KoppelmanDbar.realize_diff (polarizedKernel_jointHol _ _ _ _ (nonzero_polarization A B ha hy hne))
  have hB := lift_smoothAt B hy 2
  exact (hω.comp y (hB.differentiableAt (by decide))).continuousAlternatingMapCompContinuousLinearMap
    ((hB.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero)

/-- On the actual projective complement of the diagonal the determinant
coefficient has zero (0,4) component of its real exterior derivative. -/
theorem dbar_chartForm (A B : ProjectiveChart) {a y : V} (ha : a ∈ A.target)
    (hy : y ∈ B.target) (hne : A.point a ≠ B.point y) (v : Fin 4 → V) :
    dbarThree (chartForm A B a) y v = 0 := by
  let w := A.lift a
  let z := B.lift y
  have hGram : polarizedGram w z (star z) ≠ 0 := nonzero_polarization A B ha hy hne
  have hhol := polarizedKernel_jointHol A.pivot w z (star z) hGram
  have hω : DifferentiableAt ℝ (targetForm A.pivot w) z := KoppelmanDbar.realize_diff hhol
  have hD := ((B.hol.2.1 y hy).differentiableAt (B.hol.1.mem_nhds hy)).hasFDerivAt
  have hd := extDeriv_pullback hω (lift_smoothAt B hy 2) (by simp)
  have hzero := extDeriv_polarizedKernel A.pivot w z (star z) (by simp [w,ProjectiveChart.lift,fill])
    (KoppelmanLeray.chart_lift_zero A ha) (KoppelmanLeray.chart_lift_zero B hy) hGram
  have hcalc := KoppelmanDbar.realization_dbar hhol (fun i => fderiv ℂ B.lift y (v i))
  rw [hzero] at hcalc
  change (_ + _) / 2 = (0 : ℂ) at hcalc
  unfold dbarThree chartForm
  rw [hd, (hD.restrictScalars ℝ).fderiv]
  simpa only [targetForm, z, compContinuousLinearMap_apply, Function.comp_def,
    ContinuousLinearMap.coe_restrictScalars', map_smul] using hcalc

/-- The mixed wedge contributes -3!, and the graph volume contributes the
source Leray factor. Both are constant in the evaluation variable. -/
def lerayChartForm (A B : ProjectiveChart) (a y : V) : V [⋀^Fin 3]→L[ℝ] ℂ :=
  (-6 * KoppelmanLeray.residueFactor A a) • chartForm A B a y

theorem dbar_lerayChartForm (A B : ProjectiveChart) {a y : V} (ha : a ∈ A.target)
    (hy : y ∈ B.target) (hne : A.point a ≠ B.point y) (v : Fin 4 → V) :
    dbarThree (lerayChartForm A B a) y v = 0 := by
  let c := -6 * KoppelmanLeray.residueFactor A a
  have h : extDeriv (lerayChartForm A B a) y = c • extDeriv (chartForm A B a) y := by
    change (alternatizeUncurryFinCLM ℝ V ℂ) (fderiv ℝ (fun t => c • chartForm A B a t) y) = _
    rw [fderiv_fun_const_smul (chartForm_diff A B ha hy hne)]
    ext u
    simp [extDeriv, alternatizeUncurryFin_apply]
  have h0 := dbar_chartForm A B ha hy hne v
  unfold dbarThree at *
  rw [h]
  simp only [coe_smul, Pi.smul_apply, smul_eq_mul, ← mul_add]
  rw [mul_div_assoc, h0, mul_zero]

end
end OMA.FermatFourfold.Pham.KoppelmanOff
