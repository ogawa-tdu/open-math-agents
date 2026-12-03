import HodgeFermatIntegralCompactification
import HodgeFermatIntegralAffineSpan

/-! The integral Griffiths period and its hexagonal lattice. -/
namespace OMA.FermatFourfold.Pham
open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles OMA.IntegralSingular
noncomputable section

/-- Integrate the official Griffiths test after changing coefficients
from integral singular homology of the cubic to rational homology. -/
def integralGriffithsPeriod : (standardZ cubic).homology 4 →ₗ[ℤ] ℂ :=
  (mixedHomologyPeriod.restrictScalars ℤ).comp integralToOfficial

/-- Every Eisenstein multiple is attained by the indicated two integral
cycles, with the orientation used in the computed tube period. -/
theorem integral_period_pair (a b : ℤ) :
    integralGriffithsPeriod (a • integralPhamClass + b • integralTranslatedClass (unitMonomial 0)) =
      ((a : ℂ) + (b : ℂ) * cubicRoot) * mixedHomologyPeriod phamClass := by
  change mixedHomologyPeriod (integralToOfficial _) = _
  rw [map_add,map_smul,map_smul,integralToOfficial_pham,integralToOfficial_translated,← rotate_phamClass]
  exact integralPhamPair_period a b

/-- The image on all integral four-classes of the projective fourfold
is exactly the Eisenstein lattice scaled by the nonzero basic period. -/
theorem integral_period_image_iff (z : ℂ) :
    z ∈ LinearMap.range integralGriffithsPeriod ↔
      ∃ a b : ℤ, z = ((a : ℂ) + (b : ℂ) * cubicRoot) * mixedHomologyPeriod phamClass := by
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨u,p,hx⟩ := integral_affine_plane_decomposition (yangYuPlane 0) x
    let i := ContinuousMap.inclusion (yangYuPlane 0).carrier_subset_cubic
    have hp : mixedHomologyPeriod (integralToOfficial (integralFourMap i p)) = 0 :=
      (congrArg mixedHomologyPeriod (integralToSupported_natural i p)).trans (period_push_from_plane 0 _)
    let y := includeFourHomology Infinity.affineIncl (integralToSupported lastChart u)
    apply (period_mem_integralPhamSpan_image_iff _).mp
    refine ⟨⟨y,integral_affine_image_in_pham u⟩,?_⟩
    change mixedHomologyPeriod y = mixedHomologyPeriod (integralToOfficial x)
    rw [hx,map_add,map_add,integral_affine_natural,hp,add_zero]
  · rintro ⟨a,b,rfl⟩
    exact ⟨_,integral_period_pair a b⟩

private theorem normSq_eisenstein (a b : ℤ) :
    Complex.normSq ((a : ℂ) + (b : ℂ) * cubicRoot) = ((a^2-a*b+b^2 : ℤ) : ℝ) := by
  have hu : cubicRoot * star cubicRoot = 1 := by
    change cubicRoot * (starRingEnd ℂ) cubicRoot = 1
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,primitive_cubicRoot.norm'_eq_one (by decide)]
    norm_num
  have hc : star cubicRoot = cubicRoot^2 := by
    apply mul_left_cancel₀ (primitive_cubicRoot.ne_zero (by decide))
    rw [hu,← pow_succ',primitive_cubicRoot.pow_eq_one]
  apply Complex.ofReal_injective
  rw [← Complex.mul_conj]
  change _ * star ((a : ℂ) + (b : ℂ) * cubicRoot) = _
  rw [star_add,star_mul',star_intCast,star_intCast,hc]
  push_cast
  linear_combination (a : ℂ) * (b : ℂ) * cubicRoot_character +
    (b : ℂ)^2 * primitive_cubicRoot.pow_eq_one

/-- The shortest nonzero integral period has norm equal to that of the
basic Pham integral. -/
theorem integral_minimum_period :
    IsLeast (norm '' ((LinearMap.range integralGriffithsPeriod : Set ℂ) \ {0}))
      ‖mixedHomologyPeriod phamClass‖ := by
  let L := mixedHomologyPeriod phamClass
  have hL : L ≠ 0 := (mixed_homology_tube (1/2) (by norm_num) le_rfl).2
  constructor
  · refine ⟨L,⟨⟨integralPhamClass,?_⟩,hL⟩,rfl⟩
    exact congrArg mixedHomologyPeriod integralToOfficial_pham
  · rintro _ ⟨z,⟨hz,hz0⟩,rfl⟩
    obtain ⟨a,b,rfl⟩ := (integral_period_image_iff z).mp hz
    let w := (a : ℂ) + (b : ℂ) * cubicRoot
    change w * L ≠ 0 at hz0
    have hw := Complex.normSq_pos.mpr (left_ne_zero_of_mul hz0)
    have hN : 0 < a^2 - a*b + b^2 := by
      exact_mod_cast (normSq_eisenstein a b) ▸ hw
    have h1 : (1 : ℝ) ≤ ((a^2-a*b+b^2 : ℤ) : ℝ) := by
      exact_mod_cast (show (1 : ℤ) ≤ a^2-a*b+b^2 by omega)
    rw [← normSq_eisenstein, Complex.normSq_eq_norm_sq] at h1
    have hnorm : 1 ≤ ‖w‖ := by nlinarith [norm_nonneg w]
    change ‖L‖ ≤ ‖w*L‖
    rw [norm_mul]
    exact le_mul_of_one_le_left (norm_nonneg _) hnorm

end
end OMA.FermatFourfold.Pham
