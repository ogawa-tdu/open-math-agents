import HodgeFermatResidueTube
import HodgeFermatResidueContour

/-! # Normalized integral of the radial tube on the closed Pham chain

The integral is taken first in the positively oriented complex normal
direction, then over each official oriented simplex. The result applies to
every smooth chain in the last affine chart. A comparison with a globally
defined projective residue class requires compatibility with homology.
-/

namespace OMA.FermatFourfold.Pham
open OMA.S_wp_hodge_conjecture OMA.HolomorphicSurface OMA.ProjectorCells MeasureTheory
noncomputable section

/-- A continuous family of projective points off X over the entire affine chart. -/
def radialTube (R : ℝ) (hR : 0 < R) (hs : R ≤ 1/2) :
    C((Metric.sphere (1 : ℂ) R) × lastChart, ↥(points 5 \ cubic)) := by
  refine ⟨fun q => ⟨_,tubeLift_complement q.1.val (radial_cubic_ne_one hR hs q.1.property) q.2⟩, ?_⟩
  apply Continuous.subtype_mk
  have hc : Continuous (fun p : lastChart => chartCoordinates p.val) := by
    simp_rw [chartCoordinates_eq]
    exact continuous_subtype_val.comp lastChartEquiv.continuous
  have hl : Continuous (fun q : (Metric.sphere (1 : ℂ) R) × lastChart => tubeLift q.1.val q.2.val) := by
    apply continuous_pi
    intro i
    induction i using Fin.lastCases with
    | last => simpa only [tubeLift,chartLift,Fin.snoc_last] using
        (continuous_const : Continuous (fun _ : (Metric.sphere (1 : ℂ) R) × lastChart => (-1 : ℂ)))
    | cast i =>
      simp only [tubeLift,chartLift,Fin.snoc_castSucc,Pi.smul_apply,smul_eq_mul]
      exact (continuous_subtype_val.comp continuous_fst).mul (((continuous_apply i).comp hc).comp continuous_snd)
  apply continuous_iff_continuousAt.mpr
  intro q
  exact (differentiableAt_projPt (tubeLift_nonzero q.1.val q.2.val)).continuousAt.comp
    (f := fun t : (Metric.sphere (1 : ℂ) R) × lastChart => tubeLift t.1.val t.2.val) hl.continuousAt

/-- Iterated integral of the homogeneous double-pole form divided by 2πi. -/
def tubeSimplexPeriod (R : ℝ) (σ : Simplex 4 (HSpace 5)) : ℂ :=
  let e := simplexExtension σ
  ∫ t in OMA.S_wp_hodge_conjecture.stdSimplex 4,
    (circleIntegral (fun u => radialPullback u (e t)
      (fun k => fderiv ℝ e t (Pi.single k 1))) 1 R) / (2 * Real.pi * Complex.I)

def tubePeriod (R : ℝ) (c : Chain 4 (HSpace 5)) : ℂ :=
  c.sum fun σ q => (q : ℂ) * tubeSimplexPeriod R σ

set_option maxRecDepth 4096 in
theorem tubeSimplexPeriod_eq (R : ℝ) (hR : 0 < R) (hs : R ≤ 1/2)
    (σ : Simplex 4 (HSpace 5)) (hσ : IsSmoothSimplex σ) (hchart : ∀ b, σ b ∈ lastChart) :
    tubeSimplexPeriod R σ = (2/9 : ℂ) * simplexPeriod affineForm σ := by
  rw [tubeSimplexPeriod,simplexPeriod,← integral_const_mul]
  apply setIntegral_congr_fun affine_compact.measurableSet
  intro t ht
  have hp : simplexExtension σ t ∈ lastChart := by
    obtain ⟨b,rfl⟩ := affineSimplex_barycentric ht
    rw [simplexExtension_agrees hσ b]
    exact hchart b
  let p : lastChart := ⟨_,hp⟩
  let v := fun k : Fin 4 => fderiv ℝ (simplexExtension σ) t (Pi.single k 1)
  let a := affineForm p.val v
  change circleIntegral (fun u => radialPullback u p.val v) 1 R / _ = 2/9 * a
  have he : (fun u => radialPullback u p.val v) = (fun u => radialKernel u • a) :=
    funext fun u => radialPullback_eq u p v
  rw [he,circleIntegral.integral_smul_const,smul_eq_mul]
  calc
    _ = (circleIntegral radialKernel 1 R / (2 * Real.pi * Complex.I)) * a := by ring
    _ = _ := by rw [radialKernel_normalized_integral R hR hs]

theorem tubePeriod_eq (R : ℝ) (hR : 0 < R) (hs : R ≤ 1/2) (c : Chain 4 (HSpace 5))
    (hc : IsSmoothChain c) (hchart : ChainIn lastChart c) :
    tubePeriod R c = (2/9 : ℂ) * period affineForm c := by
  change (∑ σ ∈ c.support, (c σ : ℂ) * tubeSimplexPeriod R σ) = _ * (∑ σ ∈ c.support, _)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ hσ
  have hn := Finsupp.mem_support_iff.mp hσ
  rw [tubeSimplexPeriod_eq R hR hs σ (hc σ hn) (hchart σ hn)]
  ring

/-- The closed chain has a nonzero tube integral for every admissible radius. -/
theorem cycle_tubePeriod (R : ℝ) (hR : 0 < R) (hs : R ≤ 1/2) :
    tubePeriod R cycle.val = (2/9 : ℂ) * period affineForm cycle.val ∧
      tubePeriod R cycle.val ≠ 0 := by
  have he := tubePeriod_eq R hR hs cycle.val cycle_smooth
    (fun σ hσ t => ⟨cycle.property.1 σ hσ t, cycle_affine σ hσ t⟩)
  exact ⟨he,he ▸ mul_ne_zero (by norm_num) cycle_affineForm_period_ne_zero⟩

end
end OMA.FermatFourfold.Pham
