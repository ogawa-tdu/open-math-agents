import PhaseLinking.AlignedTriangle

/-! The conditional probability of a nonnegative triangle closure cosine. -/

namespace PhaseLinking

open MeasureTheory ProbabilityTheory Set
open scoped ComplexConjugate
noncomputable section

private theorem phaseProduct_nonneg_iff (a b : ℂ) :
    0 ≤ phaseProduct a b ↔ 0 ≤ (conj a * b).re := by
  by_cases ha : a = 0
  · simp [ha, phaseProduct, phaseUnit]
  by_cases hb : b = 0
  · simp [hb, phaseProduct, phaseUnit]
  rw [phaseProduct, phaseUnit, phaseUnit, map_div₀, Complex.conj_ofReal,
    ← mul_div_mul_comm, ← Complex.ofReal_mul, Complex.div_ofReal_re]
  rw [le_div_iff₀ (mul_pos (norm_pos_iff.mpr ha) (norm_pos_iff.mpr hb)), zero_mul]

private def planeRow (c s : ℝ) : SampleRow 2 := WithLp.toLp 2 ![(c : ℂ), (s : ℂ)]

private theorem planeRow_norm_sq (c s : ℝ) : ‖planeRow c s‖^2 = c^2+s^2 := by
  simp [EuclideanSpace.norm_sq_eq, planeRow, Fin.sum_univ_two, Complex.norm_real, sq_abs]

private theorem planeRow_projection (c s : ℝ) (z : SampleRow 2) :
    inner ℂ (planeRow c s) z = c*z 0 + s*z 1 := by
  simp [PiLp.inner_apply, planeRow, Fin.sum_univ_two, mul_comm]

private theorem symmetric_plane_energy (c s : ℝ) (z : SampleRow 2) :
    0 ≤ phaseProduct (inner ℂ (planeRow c (-s)) z) (inner ℂ (planeRow c s) z) ↔
    0 ≤ c^2 * ‖z 0‖^2 - s^2 * ‖z 1‖^2 := by
  rw [phaseProduct_nonneg_iff, planeRow_projection, planeRow_projection]
  have h := re_symmetricClosure 1 c s (z 0) (z 1)
  simp [symmetricClosure] at h
  simpa [Complex.sq_norm, sub_eq_add_neg] using
    (show 0 ≤ ((c * star (z 0) - s * star (z 1)) * (c * z 0 + s * z 1)).re ↔
      0 ≤ c^2 * Complex.normSq (z 0) - s^2 * Complex.normSq (z 1) by rw [← h]; simp)

private theorem symmetric_plane_probability (r c s : ℝ) (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (hc : c^2 = (1+r)/2) (hs : s^2 = (1-r)/2) :
    (stdGaussian (SampleRow 2)) {z | 0 ≤ phaseProduct (inner ℂ (planeRow c (-s)) z)
      (inner ℂ (planeRow c s) z)} = ENNReal.ofReal ((1+r)/2) := by
  let B := Prod.mk (r^2) ⁻¹' twoLookHighEvent
  have hB : MeasurableSet B := by
    change MeasurableSet {v : ℝ | 2 * v ≤ 1 + Real.sqrt (r^2)}
    apply measurableSet_le <;> fun_prop
  let f := fun z : SampleRow 2 => ‖z 1‖^2 / ‖z‖^2
  have heq : {z : SampleRow 2 | 0 ≤ phaseProduct (inner ℂ (planeRow c (-s)) z)
      (inner ℂ (planeRow c s) z)} = f ⁻¹' B := by
    ext z
    change (0 ≤ phaseProduct _ _) ↔ 2 * (‖z 1‖^2 / ‖z‖^2) ≤ 1 + Real.sqrt (r^2)
    rw [symmetric_plane_energy, Real.sqrt_sq hr, hc, hs]
    by_cases hz : z = 0
    · simp [hz]; linarith
    have hz' := sq_pos_of_pos (norm_pos_iff.mpr hz)
    rw [← mul_div_assoc, div_le_iff₀ hz', EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    constructor <;> intro h <;> linarith
  have hI : r^2 ∈ Icc (0 : ℝ) 1 := ⟨sq_nonneg _, by nlinarith [mul_self_le_mul_self hr hr1]⟩
  rw [heq, ← Measure.map_apply (show Measurable f by dsimp [f]; fun_prop) hB,
    show (stdGaussian (SampleRow 2)).map f = unitIntervalLaw from stdComplex_coordinate_fraction_law]
  simpa only [B, Real.sqrt_sq hr] using uniform_high_slice _ hI

/-- For two fixed rows with nonzero inner product, a fresh standard Gaussian
row has nonnegative closure cosine with probability one half plus one half
the absolute normalized overlap of the fixed rows. -/
theorem conditional_triangle_threshold {m : ℕ} (x y : SampleRow m) (hxy : inner ℂ x y ≠ 0) :
    (stdGaussian (SampleRow m)) {z | 0 ≤ rowTriangleCos x y z} =
      ENNReal.ofReal ((1 + ‖inner ℂ x y‖ / (‖x‖ * ‖y‖)) / 2) := by
  let r := ‖inner ℂ x y‖ / (‖x‖ * ‖y‖)
  obtain ⟨u, v, hu, hv, huv, hphase⟩ := aligned_triangle_rows x y hxy
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hr1 : r ≤ 1 := by
    have h : ‖inner ℂ u v‖ ≤ ‖u‖ * ‖v‖ := norm_inner_le_norm u v
    rw [huv, hu, hv, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr] at h
    exact h
  let c := Real.sqrt ((1+r)/2)
  let s := Real.sqrt ((1-r)/2)
  have hc : c^2 = (1+r)/2 := Real.sq_sqrt (by positivity)
  have hs : s^2 = (1-r)/2 := Real.sq_sqrt (by linarith)
  have hplus : ‖planeRow c s‖ = 1 := by
    nlinarith [planeRow_norm_sq c s, norm_nonneg (planeRow c s)]
  have hminus : ‖planeRow c (-s)‖ = 1 := by
    nlinarith [planeRow_norm_sq c (-s), norm_nonneg (planeRow c (-s))]
  have hgram : inner ℂ (planeRow c (-s)) (planeRow c s) = (r : ℂ) := by
    rw [planeRow_projection]
    change (c:ℂ)*c + (-s:ℝ)*s = (r:ℂ)
    exact_mod_cast (show c*c + (-s)*s = r by nlinarith)
  have hl := gaussian_projection_pair_law u v (planeRow c (-s)) (planeRow c s)
    (hu.trans hminus.symm) (hv.trans hplus.symm) (huv.trans hgram.symm)
  let E := {p : ℂ × ℂ | 0 ≤ phaseProduct p.1 p.2}
  have hE : MeasurableSet E := measurableSet_le measurable_const measurable_phaseProduct
  have h := congrArg (fun μ : Measure (ℂ × ℂ) => μ E) hl
  rw [Measure.map_apply (by fun_prop) hE, Measure.map_apply (by fun_prop) hE] at h
  calc
    _ = (stdGaussian (SampleRow m)) {z | 0 ≤ phaseProduct (inner ℂ u z) (inner ℂ v z)} :=
      measure_congr (hphase.mono fun z hz => by
        change (0 ≤ rowTriangleCos x y z) = (0 ≤ phaseProduct (inner ℂ u z) (inner ℂ v z))
        rw [hz])
    _ = _ := h.trans (symmetric_plane_probability r c s hr hr1 hc hs)

end
end PhaseLinking
