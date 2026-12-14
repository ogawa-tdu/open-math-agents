import HodgeFermatIntegralKernelGenerators

/-! The affine Pham basis gives integral coordinates for all possible
elements of the kernel of the projective coefficient map. -/
namespace OMA.FermatFourfold.Pham.IntegralCoordinates

open OMA.HodgeFourCycles OMA.IntegralSingular AffineSkeleton
noncomputable section

def coords (a : (standardZ lastChart).homology 4) : AffineModule :=
  fun j => (integralAffinePhamBasis.repr a j : ℚ)

theorem coords_int (a : (standardZ lastChart).homology 4) (j : Monomial) :
    ∃ n : ℤ, coords a j = (n : ℚ) :=
  ⟨integralAffinePhamBasis.repr a j,rfl⟩

theorem affine_coords (a : (standardZ lastChart).homology 4) :
    Infinity.affineCycleMap (coords a) = integralToSupported lastChart a := by
  classical
  have table : coords a = ∑ j, integralAffinePhamBasis.repr a j • (Pi.single j 1 : AffineModule) := by
    funext k
    simp [coords,Finset.sum_apply,Pi.single_apply]
  rw [table,map_sum]
  conv => rhs; rw [← integralAffinePhamBasis.sum_repr a]
  simp only [map_sum,map_zsmul,integralAffinePhamBasis_apply,integralToSupported_affineTranslated]

/-- If an integral affine class compactifies to rational zero then its
coordinates belong to the ten-dimensional diagonal norm subspace. -/
theorem coords_in_norm (a : (standardZ lastChart).homology 4)
    (h : integralToOfficial (compactifyIntegral a) = 0) : coords a ∈ normRelations := by
  rw [← Infinity.compactification_kernel,LinearMap.mem_ker]
  apply Subtype.ext
  exact (Infinity.affineCycleMap_compactify (coords a)).symm.trans
    ((congrArg (includeFourHomology Infinity.affineIncl) (affine_coords a)).trans
      ((integral_affine_natural a).symm.trans h))

/-- Rational zero already has degree zero integrally, and hence admits an
integral affine lift. It suffices to test rationalization on those lifts. -/
theorem reduce_to_affine (h : ∀ a, integralToOfficial (compactifyIntegral a) = 0 →
    compactifyIntegral a = 0) : Function.Injective integralToOfficial := by
  intro x y hxy
  apply sub_eq_zero.mp
  have hz : integralToOfficial (x-y) = 0 := by rw [map_sub,hxy,sub_self]
  obtain ⟨a,ha⟩ := (integral_degree_zero_iff_affine (x-y)).mp (by rw [hz,map_zero])
  change compactifyIntegral a = x-y at ha
  exact ha.symm.trans (h a (ha ▸ hz))

end
end OMA.FermatFourfold.Pham.IntegralCoordinates
