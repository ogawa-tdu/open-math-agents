import HodgeFermatKoppelmanTangent
import HodgeFermatMartinelliChangeOfVariables
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! The Gram metric at a fixed point of a Fermat chart is the pullback
of the Euclidean norm in four complex coordinates. Both the numerator
of the singular kernel and its real volume factor change with this frame. -/
namespace OMA.FermatFourfold.Pham.KoppelmanGram
open ResidueCharts Martinelli MeasureTheory Filter Set
open scoped Topology
noncomputable section

private abbrev Axes := Fin 6 × Fin 6
private abbrev Minors := EuclideanSpace ℂ Axes

private def minorMap (w : Six) : Six →ₗ[ℂ] (Axes → ℂ) :=
  LinearMap.pi fun ij => w ij.1 • LinearMap.proj ij.2 - w ij.2 • LinearMap.proj ij.1

private def plucker (w : Six) : Six →ₗ[ℂ] Minors :=
  ((Real.sqrt 2 : ℂ)⁻¹) • ((WithLp.linearEquiv 2 ℂ (Axes → ℂ)).symm.toLinearMap.comp (minorMap w))

private theorem plucker_norm_sq (w z : Six) : ‖plucker w z‖^2 = gram w z := by
  have hs : ‖(Real.sqrt 2 : ℂ)⁻¹‖^2 = 1 / 2 := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
      Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  change ‖(Real.sqrt 2 : ℂ)⁻¹ • WithLp.toLp 2 (minorMap w z)‖^2 = _
  rw [norm_smul, mul_pow, hs, EuclideanSpace.norm_sq_eq]
  change 1 / 2 * ∑ ij : Axes, ‖minor w z ij.1 ij.2‖^2 = _
  rw [Fintype.sum_prod_type]
  unfold gram
  ring

/-- A normalized complex frame for the positive Gram form induced by
the differential of the holomorphic lift at a specific chart point. -/
theorem exists_tangent_gram_frame (A : ProjectiveChart) {x : V} (hx : x ∈ A.target) :
    ∃ L : V ≃L[ℂ] V, ∀ v, radiusSq (L v) = gram (A.lift x) (fderiv ℂ A.lift x v) := by
  let M := (plucker (A.lift x)).comp (fderiv ℂ A.lift x).toLinearMap
  have hnorm (v : V) : ‖M v‖ ^ 2 = gram (A.lift x) (fderiv ℂ A.lift x v) :=
    plucker_norm_sq _ _
  have hi : Function.Injective M := by
    apply (injective_iff_map_eq_zero M).mpr
    intro v hv
    have hb := tangent_gram_lower_bound A hx v
    rw [← hnorm, hv, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero] at hb
    by_contra hn
    exact (radiusSq_pos hn).not_ge hb
  let E := LinearEquiv.ofInjective M hi
  have hdim : Module.finrank ℂ (LinearMap.range M) = 4 := by
    rw [← E.finrank_eq]
    simp
  let B := (stdOrthonormalBasis ℂ (LinearMap.range M)).reindex (finCongr hdim)
  let L := E.trans (B.repr.toLinearEquiv.trans (WithLp.linearEquiv 2 ℂ (Fin 4 → ℂ)))
  refine ⟨L.toContinuousLinearEquiv, fun v => ?_⟩
  change (∑ j, ‖(B.repr (E v)) j‖^2) = _
  rw [← EuclideanSpace.norm_sq_eq, B.repr.norm_map]
  exact hnorm v

def tangentFrame (A : ProjectiveChart) {x : V} (hx : x ∈ A.target) : V ≃L[ℂ] V :=
  (exists_tangent_gram_frame A hx).choose

theorem tangentFrame_metric (A : ProjectiveChart) {x : V} (hx : x ∈ A.target) (v : V) :
    radiusSq (tangentFrame A hx v) = gram (A.lift x) (fderiv ℂ A.lift x v) :=
  (exists_tangent_gram_frame A hx).choose_spec v

/-- The signed real volume factor of a complex frame. -/
def frameJacobian (L : V ≃L[ℂ] V) : ℝ := ‖L.toContinuousLinearMap.det‖^2

theorem frame_real_det (L : V ≃L[ℂ] V) (z : V) : (fderiv ℝ L z).det = frameJacobian L := by
  change (fderiv ℝ L.toContinuousLinearMap z).det = _
  rw [(L.toContinuousLinearMap.hasFDerivAt.restrictScalars ℝ).fderiv]
  simp [frameJacobian, ContinuousLinearMap.det, LinearMap.det_restrictScalars,
    Algebra.norm_complex_eq, Complex.normSq_eq_norm_sq]

theorem frameJacobian_pos (L : V ≃L[ℂ] V) : 0 < frameJacobian L := by
  apply sq_pos_of_pos
  apply norm_pos_iff.mpr
  change LinearMap.det L.toLinearEquiv.toLinearMap ≠ 0
  intro h
  have he := L.toLinearEquiv.det_mul_det_symm
  simp [h] at he

/-- Unit mass in the weak limit for the frozen Gram denominator. The real
Jacobian multiplying the density is constant in the tangent variable. -/
theorem frozen_density_tendsto (A : ProjectiveChart) {x : V} (hx : x ∈ A.target)
    {φ : V → ℂ} (hφ : Continuous φ) (hs : HasCompactSupport φ) :
    Tendsto (fun ε : ℝ => ∫ v : V, frameJacobian (tangentFrame A hx) •
      (((6 / Real.pi^4) * (4 * ε / (gram (A.lift x) (fderiv ℂ A.lift x v) + ε)^5)) • φ v))
      (𝓝[>] 0) (𝓝 (φ 0)) := by
  let L := tangentFrame A hx
  have ht : tsupport (φ ∘ L.symm) ⊆ L '' Set.univ := by simp [L.surjective.range_eq]
  have h := tendsto_normalizedDensity_changeCoordinates (f := L) MeasurableSet.univ L.injective.injOn
    (fun z _ => (L.toContinuousLinearMap.restrictScalars ℝ).differentiableAt)
    0 (hφ.comp L.symm.continuous) (hs.comp_homeomorph L.symm.toHomeomorph) ht
  simpa only [setIntegral_univ, frame_real_det, abs_of_pos (frameJacobian_pos L), map_zero,
    sub_zero, Function.comp_apply, L.symm_apply_apply, normalizedDensity, regularizedDensity,
    L, tangentFrame_metric] using h

/-- The singular numerator and the test derivative are both transported
by the frame. With the positive Jacobian they give the unit Dirac current. -/
theorem frozen_singular_diagonal (A : ProjectiveChart) {x : V} (hx : x ∈ A.target)
    {φ : V → ℂ} (hφ : ContDiff ℝ 1 φ) (hs : HasCompactSupport φ) :
    let L := tangentFrame A hx;
    -(6 / (Real.pi : ℂ)^4) * (∑ i, ∫ v : V, frameJacobian L •
      ((star (L v i) / ((gram (A.lift x) (fderiv ℂ A.lift x v) : ℝ) : ℂ)^4) *
        wirtinger (φ ∘ L.symm) (L v) i)) = φ 0 := by
  let L := tangentFrame A hx
  have ht : tsupport (φ ∘ L.symm) ⊆ L '' Set.univ := by simp [L.surjective.range_eq]
  have h := distributional_divergence_changeCoordinates_pos (f := L) (φ := φ ∘ L.symm)
    MeasurableSet.univ L.injective.injOn
    (fun z _ => (L.toContinuousLinearMap.restrictScalars ℝ).differentiableAt)
    (fun z _ => (frame_real_det L z).symm ▸ frameJacobian_pos L) 0
    (hφ.comp (L.symm.toContinuousLinearMap.restrictScalars ℝ).contDiff)
    (hs.comp_homeomorph L.symm.toHomeomorph) ht
  simpa only [setIntegral_univ, frame_real_det, map_zero, sub_zero, Function.comp_apply,
    L.symm_apply_apply, coefficient, L, tangentFrame_metric] using h

end
end OMA.FermatFourfold.Pham.KoppelmanGram
