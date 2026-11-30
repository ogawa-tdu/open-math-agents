import PhaseLinking.IsotropicRows
import PhaseLinking.GaussianCoordinates

/-! Integration over three independent Gaussian rows, with two samples in each row. -/

namespace PhaseLinking

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section

private theorem uniform_ae_interior : ∀ᵐ u ∂unitIntervalLaw, u ∈ Ioo 0 1 := by
  unfold unitIntervalLaw
  have hn (a : ℝ) : ∀ᵐ u ∂volume.restrict (Icc (0 : ℝ) 1), u ≠ a := by
    apply ae_iff.mpr
    simpa only [not_not, ofPred_eq_eq_singleton] using
      (measure_singleton (μ := volume.restrict (Icc (0 : ℝ) 1)) a)
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (0:ℝ)) (b := 1)),
    hn 0, hn 1] with u hu h0 h1
  exact ⟨lt_of_le_of_ne hu.1 (Ne.symm h0), lt_of_le_of_ne hu.2 h1⟩

private theorem uniform_interior_of_law {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ} (hm : Measurable f) (hl : μ.map f = unitIntervalLaw) :
    ∀ᵐ x ∂μ, f x ∈ Ioo 0 1 := by
  have hp : MeasurePreserving f μ unitIntervalLaw := ⟨hm, hl⟩
  exact hp.quasiMeasurePreserving.tendsto_ae uniform_ae_interior

private theorem fraction_law : twoLookGaussian.map coordinateFraction = unitIntervalLaw :=
  stdComplex_coordinate_fraction_law

private theorem ae_row_nonzero : ∀ᵐ x ∂twoLookGaussian, x ≠ 0 := by
  have hm : Measurable coordinateFraction := by unfold coordinateFraction; fun_prop
  filter_upwards [uniform_interior_of_law hm fraction_law] with x hx
  intro heq
  simpa [heq, coordinateFraction] using hx.1

private theorem ae_overlap_interior {x : TwoLookRow} (hx : x ≠ 0) :
    ∀ᵐ y ∂twoLookGaussian, pairOverlap x y ∈ Ioo 0 1 := by
  have hm := (measurable_pairOverlap x).pow_const 2
  filter_upwards [uniform_interior_of_law hm (pairOverlap_sq_law fraction_law hx)] with y hy
  have hn : 0 ≤ pairOverlap x y := norm_nonneg _
  constructor <;> nlinarith [hy.1, hy.2, sq_nonneg (pairOverlap x y - 1)]

/-- Almost surely all three Gram phases have nonzero inputs. -/
theorem ae_three_inner_ne_zero :
    ∀ᵐ p : TwoLookRow × TwoLookRow × TwoLookRow ∂twoLookGaussian.prod
      (twoLookGaussian.prod twoLookGaussian), inner ℂ p.1 p.2.1 ≠ 0 ∧
      inner ℂ p.2.1 p.2.2 ≠ 0 ∧ inner ℂ p.2.2 p.1 ≠ 0 := by
  apply (Measure.ae_prod_iff_ae_ae (by measurability)).mpr
  filter_upwards [ae_row_nonzero] with x hx
  apply (Measure.ae_prod_iff_ae_ae (by measurability)).mpr
  filter_upwards [ae_overlap_interior hx, ae_row_nonzero] with y hxy hy
  filter_upwards [ae_overlap_interior hx, ae_overlap_interior hy] with z hxz hyz
  refine ⟨inner_ne_zero_of_pairOverlap_pos hxy.1, inner_ne_zero_of_pairOverlap_pos hyz.1, ?_⟩
  intro hz
  exact inner_ne_zero_of_pairOverlap_pos hxz.1
    (by simpa only [inner_conj_symm, map_zero] using congrArg (starRingEnd ℂ) hz)

/-- The real closure product is nonnegative with probability exactly 5/6 under the
product law of the original rows. -/
theorem twoLook_closure_probability :
    (twoLookGaussian.prod (twoLookGaussian.prod twoLookGaussian))
      {p : TwoLookRow × TwoLookRow × TwoLookRow | 0 ≤ (rowClosure p.1 p.2.1 p.2.2).re} =
      ENNReal.ofReal (5/6) := by
  let g := fun u : ℝ => ENNReal.ofReal ((1 + Real.sqrt u) / 2)
  have hg : Measurable g := by dsimp [g]; fun_prop
  have hintegral : ∫⁻ u, g u ∂unitIntervalLaw = ENNReal.ofReal (5/6) := by
    rw [← twoLook_uniform_probability, Measure.prod_apply (by apply measurableSet_le <;> fun_prop)]
    apply lintegral_congr_ae
    filter_upwards [uniform_ae_interior] with u hu
    exact (uniform_high_slice _ ⟨hu.1.le, hu.2.le⟩).symm
  have hevent : MeasurableSet {p : TwoLookRow × TwoLookRow × TwoLookRow |
      0 ≤ (rowClosure p.1 p.2.1 p.2.2).re} :=
    measurableSet_le measurable_const (Complex.measurable_re.comp measurable_rowClosure)
  rw [Measure.prod_apply hevent]
  calc
    _ = ∫⁻ _ : TwoLookRow, ENNReal.ofReal (5/6) ∂twoLookGaussian := by
      apply lintegral_congr_ae
      filter_upwards [ae_row_nonzero] with x hx
      have hs : MeasurableSet (Prod.mk x ⁻¹' {p : TwoLookRow × TwoLookRow × TwoLookRow |
          0 ≤ (rowClosure p.1 p.2.1 p.2.2).re}) := hevent.preimage (by fun_prop)
      rw [Measure.prod_apply hs]
      calc
        _ = ∫⁻ y, g (pairOverlap x y ^ 2) ∂twoLookGaussian := by
          apply lintegral_congr_ae
          filter_upwards [ae_overlap_interior hx] with y hy
          simpa [g, Real.sqrt_sq hy.1.le] using closure_halfspace_probability fraction_law x y hy.1 hy.2
        _ = _ := by
          rw [← lintegral_map hg ((measurable_pairOverlap x).pow_const 2),
            pairOverlap_sq_law fraction_law hx, hintegral]
    _ = _ := by simp

end
end PhaseLinking
