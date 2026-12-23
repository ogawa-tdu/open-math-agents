import HodgeFermatMartinelliTransitions
import HodgeFermatMartinelliChangeOfVariables

/-! The signed diagonal term on an overlap of two intrinsic four-coordinate
charts of the Fermat cubic. Both integrals use product Lebesgue volume in
their own coordinates. -/
namespace OMA.FermatFourfold.Pham.ResidueCharts.ProjectiveChart
open OMA.FermatFourfold.Pham.Martinelli MeasureTheory Filter Set
open scoped Topology
noncomputable section

/-- On a common chart point, the coordinate substitution takes the two
centers of the diagonal kernel to each other. -/
theorem transition_center (A B : ProjectiveChart) {x : cubic}
    (hx : x ∈ A.toOpenPartialHomeomorph.source) :
    A.transition B (A.toOpenPartialHomeomorph x) = B.toOpenPartialHomeomorph x := by
  change B.toOpenPartialHomeomorph
    (A.toOpenPartialHomeomorph.symm (A.toOpenPartialHomeomorph x)) = _
  rw [A.toOpenPartialHomeomorph.left_inv hx]

/-- The target-coordinate integral and its signed source-coordinate expression
both give evaluation with coefficient +1 at the same projective point. -/
theorem oriented_overlap_diagonal (A B : ProjectiveChart) {x : cubic}
    (hx : x ∈ A.toOpenPartialHomeomorph.source ∩ B.toOpenPartialHomeomorph.source)
    {φ : V → ℂ} (hφ : ContDiff ℝ 1 φ) (hs : HasCompactSupport φ)
    (ht : tsupport φ ⊆ (A.transition B).target) :
    let T := A.transition B
    let b := B.toOpenPartialHomeomorph x
    (-(6 / (Real.pi : ℂ)^4) * (∑ i, ∫ y in T.target,
      coefficient i (y - b) * wirtinger φ y i) = φ b) ∧
    (-(6 / (Real.pi : ℂ)^4) * (∑ i, ∫ z in T.source, (fderiv ℝ T z).det •
      (coefficient i (T z - b) * wirtinger φ (T z) i)) = φ b) := by
  let T := A.transition B
  have him : tsupport φ ⊆ T '' T.source := by rwa [T.image_source_eq_target]
  refine ⟨distributional_divergence_on T.target _ hφ hs ht, ?_⟩
  have h := distributional_divergence_changeCoordinates_pos T.open_source.measurableSet T.injOn
    (fun z hz => (A.transition_hol B hz).restrictScalars ℝ)
    (fun z hz => A.transition_det_pos B hz) (A.toOpenPartialHomeomorph x) hφ hs him
  simpa only [T, A.transition_center B hx.1] using h

/-- At each fixed regularization scale the target density has exactly this
signed pullback. The density itself need not be radial in the source coordinates. -/
theorem integral_oriented_overlap (A B : ProjectiveChart) (ε : ℝ) (b : V) (φ : V → ℂ) :
    let T := A.transition B
    (∫ y in T.target, normalizedDensity ε (y - b) • φ y) =
      ∫ z in T.source, (fderiv ℝ T z).det • (normalizedDensity ε (T z - b) • φ (T z)) := by
  let T := A.transition B
  have h := integral_target_eq_integral_abs_det_fderiv_smul (f := T) volume
    (fun z hz => ((A.transition_hol B hz).restrictScalars ℝ).hasFDerivAt)
    (fun y => normalizedDensity ε (y - b) • φ y)
  refine h.trans (setIntegral_congr_fun T.open_source.measurableSet ?_)
  intro z hz
  simp [abs_of_pos (A.transition_det_pos B hz), T]

/-- The normalized densities pulled back through the transition also recover
the same point in the positive-regularization limit. -/
theorem tendsto_oriented_overlap (A B : ProjectiveChart) {x : cubic}
    (hx : x ∈ A.toOpenPartialHomeomorph.source ∩ B.toOpenPartialHomeomorph.source)
    {φ : V → ℂ} (hφ : Continuous φ) (hs : HasCompactSupport φ)
    (ht : tsupport φ ⊆ (A.transition B).target) :
    let T := A.transition B
    let b := B.toOpenPartialHomeomorph x
    Tendsto (fun ε : ℝ => ∫ z in T.source, (fderiv ℝ T z).det •
      (normalizedDensity ε (T z - b) • φ (T z))) (𝓝[>] 0) (𝓝 (φ b)) := by
  let T := A.transition B
  have him : tsupport φ ⊆ T '' T.source := by rwa [T.image_source_eq_target]
  have h := tendsto_normalizedDensity_changeCoordinates T.open_source.measurableSet T.injOn
    (fun z hz => (A.transition_hol B hz).restrictScalars ℝ)
    (A.toOpenPartialHomeomorph x) hφ hs him
  rw [show T (A.toOpenPartialHomeomorph x) = _ from A.transition_center B hx.1] at h
  apply h.congr
  intro ε
  apply setIntegral_congr_fun T.open_source.measurableSet
  intro z hz
  simp [abs_of_pos (A.transition_det_pos B hz), T]

end
end OMA.FermatFourfold.Pham.ResidueCharts.ProjectiveChart
