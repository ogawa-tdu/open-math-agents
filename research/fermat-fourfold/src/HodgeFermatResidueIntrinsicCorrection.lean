import HodgeFermatKoppelmanSmoothTop
import HodgeFermatGlobalResidueMixed

/-! The conjugate of the actual (4,0) correction is a smooth projective
top form in the Fermat graph atlas. -/
namespace OMA.FermatFourfold.Pham.GlobalResidue
open OMA.S_wp_hodge_conjecture ResidueCharts KoppelmanOff Filter
open scoped Topology ContDiff
noncomputable section
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] correction volume mass normal contraction

private abbrev Four := Martinelli.V
private abbrev standard : Fin 4 → Four := (1 : Matrix (Fin 4) (Fin 4) ℂ)

private def graphCorrection (A : ProjectiveChart) (y : Four) (v : Fin 4 → Four) : ℂ :=
  correction (A.point y) (fun i => fderiv ℝ A.point y (v i))

private def graphComplexForm (A : ProjectiveChart) (y : Four) : Four [⋀^Fin 4]→L[ℂ] ℂ :=
  let z := A.lift y
  let Ω := ((volume.curryLeft z).curryLeft (normal z)).compContinuousLinearMap (fderiv ℂ A.lift y)
  ((-2/9 : ℂ) / (mass z : ℂ)^3) • (contraction z • Ω)

private theorem graphComplexForm_eq (A : ProjectiveChart) {y : Four} (hy : y ∈ A.target)
    (v : Fin 4 → Four) : graphCorrection A y v = graphComplexForm A y v := by
  have hd := (A.hol.2.1 y hy).differentiableAt (A.hol.1.mem_nhds hy)
  unfold graphCorrection ProjectiveChart.point
  rw [correction_pullback (A.hol.2.2 y hy).1 (hd.restrictScalars ℝ), (hd.hasFDerivAt.restrictScalars ℝ).fderiv]
  rfl

private theorem graph_det (A : ProjectiveChart) {y : Four} (hy : y ∈ A.target)
    (v : Fin 4 → Four) : graphCorrection A y v = graphCorrection A y standard * Matrix.det v := by
  let D := (graphComplexForm A y).toAlternatingMap
  let e := Pi.basisFun ℂ (Fin 4)
  have he : (fun i => e i) = standard := by
    funext i j
    simp [e,Pi.basisFun_apply,standard,Matrix.one_apply,Pi.single_apply,eq_comm]
  rw [graphComplexForm_eq A hy,graphComplexForm_eq A hy]
  change D v = D standard * _
  calc
    D v = (D e • e.det) v := DFunLike.congr_fun (D.eq_smul_basis_det e) v
    _ = _ := by
      simp only [AlternatingMap.smul_apply,smul_eq_mul,e,Pi.basisFun_det_apply]
      exact congrArg (· * Matrix.det v) (congrArg D he)

/-- Top coefficient of the conjugated residue correction in the graph coordinates. -/
def conjugateCorrectionCoeff (A : ProjectiveChart) (y : Four) : ℂ :=
  star (graphCorrection A y standard)

theorem conjugateCorrection_eval (A : ProjectiveChart) {y : Four} (hy : y ∈ A.target)
    (v : Fin 4 → Four) :
    conjugateCorrectionCoeff A y * ProjectiveChart.antiTopFrame v =
      star (correction (A.point y) (fun i => fderiv ℝ A.point y (v i))) := by
  change star (graphCorrection A y standard) * star (Matrix.det v) = star (graphCorrection A y v)
  rw [graph_det A hy v,star_mul]
  exact mul_comm _ _

theorem conjugateCorrectionCoeff_smooth (A : ProjectiveChart) :
    ContDiffOn ℝ ∞ (conjugateCorrectionCoeff A) A.target := by
  intro y hy
  apply ContDiffAt.contDiffWithinAt
  have hp : ContDiffAt ℝ ∞ A.point y :=
    contDiffAt_infty.mpr fun n => (A.point_smoothOn n).contDiffAt (A.hol.1.mem_nhds hy)
  have hC : ContDiffAt ℝ ∞ correction (A.point y) := contDiffAt_infty.mpr fun n => (correction_smooth n).contDiffAt
  let L : (HSpace 5 [⋀^Fin 4]→L[ℝ] ℂ) →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin 4 => HSpace 5) ℂ :=
    ContinuousAlternatingMap.toContinuousMultilinearMapCLM ℝ
  let P (z : Four) := (correction (A.point z), fun i => fderiv ℝ A.point z (standard i))
  have hP : ContDiffAt ℝ ∞ P y := (hC.comp y hp).prodMk (contDiffAt_pi.mpr fun _ =>
    (hp.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const)
  exact Complex.conjCLE.contDiff.contDiffAt.comp y (L.analyticAt_uncurry_of_multilinear.contDiffAt.comp (f := P) y hP)

private theorem correction_overlap (A B : ProjectiveChart) {y : Four} (hy : y ∈ (A.transition B).source) :
    conjugateCorrectionCoeff A y =
      conjugateCorrectionCoeff B (A.transition B y) * A.antiMultiplier B y := by
  let T := A.transition B
  have hb : T y ∈ B.target := (T.map_source hy).1
  have he : (B.point ∘ T) =ᶠ[𝓝 y] A.point := by
    filter_upwards [T.open_source.mem_nhds hy] with z hz using A.transition_point_eq B hz
  have hd := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp y ((B.point_smoothOn 1).differentiableOn one_ne_zero _ hb |>.differentiableAt (B.hol.1.mem_nhds hb))
    ((A.transition_hol B hy).restrictScalars ℝ)] at hd
  have hf := conjugateCorrection_eval B hb (fun i => fderiv ℝ T y (standard i))
  rw [A.topFrame_transition B hy,ProjectiveChart.antiTopFrame_standard,mul_one,A.transition_point_eq B hy] at hf
  rw [hf]
  change star (correction (A.point y) _) = _
  rw [← hd]
  rfl

/-- The actual (0,4) input to the projective Koppelman integral. -/
def conjugateCorrection : ProjectiveTopForm where
  coeff := conjugateCorrectionCoeff
  regular A := (conjugateCorrectionCoeff_smooth A).of_le (by simp)
  overlap A B _ hy := correction_overlap A B hy

end
end OMA.FermatFourfold.Pham.GlobalResidue
