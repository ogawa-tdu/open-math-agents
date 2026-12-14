import HodgeFermatIntegralDeck
import HodgeFermatIntegralPlaneSaturation
import HodgeFermatIntegralCoordinates
import HodgeFermatPhamNormMinor

/-! Integral Looijenga relations for the cubic. The ten chosen orbit sums
span the compactification kernel over the integers. Their image is already
saturated in the integral affine group. -/
namespace OMA.FermatFourfold.Pham
open OMA.HodgeFourCycles OMA.IntegralSingular AffineSkeleton IntegralCoordinates IntegralDeck
noncomputable section

private abbrev AffineH4 := (standardZ lastChart).homology 4

def integralNorm : AffineH4 →ₗ[ℤ] AffineH4 :=
  LinearMap.id + onAffine + onAffine.comp onAffine

def integralNormColumn (i : Fin 10) : AffineH4 :=
  integralNorm (integralAffinePhamBasis (NormMinor.pivot i))

theorem integralNormColumn_cast (i : Fin 10) :
    integralToSupported lastChart (integralNormColumn i) =
      Infinity.affineCycleMap (NormMinor.raw.toLin' (Pi.single (NormMinor.pivot i) 1)) := by
  rw [NormMinor.raw_apply]
  exact integralToSupported_raw _

/-- The rational vanishing test on an integral affine class yields
an integral expression in the ten designated norm columns. -/
theorem integral_relation_expansion (x : AffineH4)
    (h : integralToOfficial (compactifyIntegral x) = 0) :
    ∃ a : Fin 10 → ℤ, x = ∑ i, a i • integralNormColumn i := by
  obtain ⟨a,ha⟩ := NormMinor.integral_relations (coords x) (coords_in_norm x h) (coords_int x)
  refine ⟨a,integralToSupported_affine_injective ?_⟩
  rw [← affine_coords,ha]
  simp only [map_sum,map_zsmul,integralNormColumn_cast]

/-- The ten relations are independent over ℤ, as can be read off from
the unimodular 10 by 10 submatrix. -/
theorem integralNormColumn_independent : LinearIndependent ℤ integralNormColumn := by
  apply Fintype.linearIndependent_iff.mpr
  intro a ha k
  have hv := congrArg (integralToSupported lastChart) ha
  simp only [map_sum,map_zsmul,integralNormColumn_cast,map_zero] at hv
  have hz : (∑ i, a i • NormMinor.column i : normRelations) = 0 := by
    apply Subtype.ext
    apply Infinity.affineCycleMap_bijective.1
    rw [Submodule.coe_sum,Submodule.coe_zero,map_sum,map_zero]
    simp only [map_zsmul,Submodule.coe_smul_of_tower]
    exact hv
  have e := congrArg NormMinor.restrict hz
  rw [NormMinor.restrict_sum,map_zero] at e
  have he : NormMinor.corner.mulVec a = 0 := by
    funext r
    apply Int.cast_injective (α := ℚ)
    exact (congrFun e r).trans Int.cast_zero.symm
  have hi := Matrix.mulVec_injective_of_det_ne_zero NormMinor.corner_unimodular.ne_zero
  exact congrFun (hi (he.trans (Matrix.mulVec_zero _).symm)) k

theorem integral_compactification_kernel :
    LinearMap.ker compactifyIntegral = Submodule.span ℤ (Set.range integralNormColumn) := by
  apply le_antisymm
  · intro x hx
    obtain ⟨a,ha⟩ := integral_relation_expansion x (by rw [LinearMap.mem_ker.mp hx,map_zero])
    exact (Submodule.mem_span_range_iff_exists_fun ℤ).mpr ⟨a,ha.symm⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact norm_compactify _

theorem integral_compactification_kernel_eq_norm :
    LinearMap.ker compactifyIntegral = LinearMap.range integralNorm := by
  apply le_antisymm
  · rw [integral_compactification_kernel]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨integralAffinePhamBasis (NormMinor.pivot i),rfl⟩
  · rintro _ ⟨a,rfl⟩
    exact norm_compactify a

theorem integral_compactification_kernel_rank :
    Module.finrank ℤ (LinearMap.ker compactifyIntegral) = 10 := by
  rw [integral_compactification_kernel,finrank_span_eq_card integralNormColumn_independent,
    Fintype.card_fin]

/-- Rationalization of the full integral fourth homology of the cubic is injective. -/
theorem integralToOfficial_injective : Function.Injective integralToOfficial := by
  apply reduce_to_affine
  intro x hx
  obtain ⟨a,ha⟩ := integral_relation_expansion x hx
  apply LinearMap.mem_ker.mp
  rw [integral_compactification_kernel]
  exact (Submodule.mem_span_range_iff_exists_fun ℤ).mpr ⟨a,ha.symm⟩

theorem integral_H4_torsion_free (x : (standardZ cubic).homology 4)
    (hx : ∃ m : ℤ, m ≠ 0 ∧ m • x = 0) : x = 0 :=
  integralToOfficial_injective (((integralToSupported_zero_iff_torsion cubic x).mpr hx).trans
    (map_zero integralToOfficial).symm)

end
end OMA.FermatFourfold.Pham
