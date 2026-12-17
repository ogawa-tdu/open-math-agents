import HodgeFermatKoppelmanAnnulus
import HodgeFermatKoppelmanCofactorMetric
import HodgeFermatKoppelmanProjective
import HodgeFermatKoppelmanNormalization

/-! The actual Leray chart three-form has a weak tangent limit on the
fixed annulus. Its coefficient includes the signed mixed wedge and the
positive Jacobian of the tangent Gram frame. -/
namespace OMA.FermatFourfold.Pham.KoppelmanOff
open ResidueCharts KoppelmanLeray KoppelmanGram Martinelli MeasureTheory Filter
open scoped Topology
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

private theorem residue_profile (A : ProjectiveChart) {x : V} (hx : x ∈ A.target) (v : V)
    (b : Fin 3 → V) :
    residueFactor A x * profileNumerator A.pivot (A.lift x) (A.lift x)
      (star (fderiv ℂ A.lift x v)) (fun i => star (fderiv ℝ A.lift x (b i))) =
      (frameJacobian (tangentFrame A hx) : ℂ) * star (Matrix.of (Fin.cons v b)).det := by
  let S := fderiv ℂ A.lift x
  have hS : fderiv ℝ A.lift x = S.restrictScalars ℝ :=
    (((A.hol.2.1 x hx).differentiableAt (A.hol.1.mem_nhds hx)).hasFDerivAt.restrictScalars ℝ).fderiv
  have hrows : Fin.cons (affineNumerator A.pivot (A.lift x) (star (S v)))
      (fun i => affineNumerator A.pivot (A.lift x) (star (S (b i)))) =
      fun i => affineNumerator A.pivot (A.lift x) (star (S ((Fin.cons v b : Fin 4 → V) i))) := by
    funext i
    induction i using Fin.cases <;> rfl
  refine Eq.trans ?_ (frozen_determinant_jacobian A hx (Fin.cons v b))
  simp only [profileNumerator, hS, ContinuousLinearMap.coe_restrictScalars']
  exact congrArg (fun rows => residueFactor A x * determinant
    (Fin.cons (affineRow A.pivot (Hefer.Projective.weightedHefer (A.lift x) (A.lift x))) rows)) hrows

theorem lerayChartForm_annulus_limit (A : ProjectiveChart) {x : V} (hx : x ∈ A.target)
    (b : Fin 3 → V) {ψ : V → ℂ} (hψ : ContinuousOn ψ unitAnnulus) :
    Tendsto (fun t : ℂ => ∫ v in unitAnnulus, ψ v * (((‖t‖ : ℂ)^8 / star t) *
      lerayChartForm A A x (x+t • v) b)) (𝓝[≠] 0)
      (𝓝 (∫ v in unitAnnulus, ψ v * ((-6 * (frameJacobian (tangentFrame A hx) : ℂ) *
        star (Matrix.of (Fin.cons v b)).det) / (gram (A.lift x) (fderiv ℂ A.lift x v) : ℂ)^4))) := by
  let U (y : V) (i : Fin 3) := star (fderiv ℝ A.lift y (b i))
  have hU (y : V) (hy : y ∈ A.target) (i : Fin 3) : DifferentiableAt ℝ (fun s => U s i) y := by
    have hd := ((lift_smoothAt A hy 2).fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
    exact (hd.clm_apply (differentiableAt_const (c := b i))).star
  let c := -6 * residueFactor A x
  have hl := kernel_annulus_limit A hx hU (ψ := fun v => c * ψ v) (continuousOn_const.mul hψ)
  have hleft (t : ℂ) (v : V) : (c * ψ v) * (((‖t‖ : ℂ)^8 / star t) *
      polarizedKernel A.pivot (A.lift x) (A.lift (x+t • v)) (star (A.lift (x+t • v))) (U (x+t • v))) =
      ψ v * (((‖t‖ : ℂ)^8 / star t) * lerayChartForm A A x (x+t • v) b) := by
    let q := polarizedKernel A.pivot (A.lift x) (A.lift (x+t • v)) (star (A.lift (x+t • v))) (U (x+t • v))
    change (c * ψ v) * (_ * q) = ψ v * (_ * (c * q))
    ring
  have hright (v : V) : (c * ψ v) * (profileNumerator A.pivot (A.lift x) (A.lift x)
      (star (fderiv ℂ A.lift x v)) (U x) / (gram (A.lift x) (fderiv ℂ A.lift x v) : ℂ)^4) =
      ψ v * ((-6 * (frameJacobian (tangentFrame A hx) : ℂ) * star (Matrix.of (Fin.cons v b)).det) /
        (gram (A.lift x) (fderiv ℂ A.lift x v) : ℂ)^4) := by
    have h := residue_profile A hx v b
    dsimp only [U,c]
    linear_combination (-6 * ψ v / (gram (A.lift x) (fderiv ℂ A.lift x v) : ℂ)^4) * h
  simpa only [hleft, hright] using hl

/-- Inserting the four normalized Koszul factors and converting complex
volume to real volume recovers the numerical Bochner–Martinelli constant. -/
theorem normalized_lerayChartForm_annulus_limit (A : ProjectiveChart) {x : V} (hx : x ∈ A.target)
    (b : Fin 3 → V) {ψ : V → ℂ} (hψ : ContinuousOn ψ unitAnnulus) :
    Tendsto (fun t : ℂ => ((2 * Complex.I)^4 * Hefer.normalization⁻¹^4) *
      (∫ v in unitAnnulus, ψ v * (((‖t‖ : ℂ)^8 / star t) * lerayChartForm A A x (x+t • v) b)))
      (𝓝[≠] 0) (𝓝 (∫ v in unitAnnulus, ψ v * ((-6 / (Real.pi : ℂ)^4) *
        (frameJacobian (tangentFrame A hx) : ℂ) * star (Matrix.of (Fin.cons v b)).det /
          (gram (A.lift x) (fderiv ℂ A.lift x v) : ℂ)^4))) := by
  let c := (2 * Complex.I)^4 * Hefer.normalization⁻¹^4
  have hc : c * (-6) = -6 / (Real.pi : ℂ)^4 := by
    rw [← flat_normalization_constant]
    dsimp [c]
    ring
  have h := (lerayChartForm_annulus_limit A hx b hψ).const_mul c
  convert h using 2
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact .of_forall fun v => by
    rw [← hc]
    ring

end
end OMA.FermatFourfold.Pham.KoppelmanOff
