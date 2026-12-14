import HodgeFermatIntegralPlaneEquality

/-! Integral middle classes satisfying the official period tests. The
integer coefficients are recovered from the 21 auxiliary intersections. -/
namespace OMA.FermatFourfold.Pham
open OMA.HodgeFourCycles OMA.IntegralSingular Matrix
noncomputable section

private abbrev H := (standardZ cubic).homology 4

/-- A class in integral singular homology passes the official rational
middle Hodge tests exactly when it has unique integral plane coordinates. -/
theorem integral_hodge_iff_unique_planes (x : H) :
    integralToOfficial x ∈ diagonalFourClasses cubic ↔
      ∃! a : Fin 21 → ℤ, x = ∑ i, a i • integralYangYuClass i := by
  rw [diagonal_eq_single_period_kernel]
  exact integral_period_zero_iff_unique_planes x

def integralAuxiliary (x : H) (i : Fin 21) : ℤ := integralPlaneEvaluation (auxiliaryPlane i) x

theorem integralAuxiliary_yangYu (i j : Fin 21) :
    integralAuxiliary (integralYangYuClass j) i = auxiliaryIncidence i j := by
  apply Int.cast_injective (α := ℚ)
  rw [integralAuxiliary,integralPlaneEvaluation_cast,integralToOfficial_yangYu]
  exact auxiliaryEvaluation_yangYu i j

theorem integralAuxiliary_pham (i : Fin 21) (j : Monomial) :
    integralAuxiliary (compactifyIntegral (AffineSkeleton.integralAffinePhamBasis j)) i =
      AuxiliarySigns.column j i := by
  apply Int.cast_injective (α := ℚ)
  rw [integralAuxiliary,integralPlaneEvaluation_cast]
  exact AuxiliarySigns.auxiliary_intersection j i

/-- The numerator of each coefficient is divisible by nine. -/
theorem numerator_plane_sum (a : Fin 21 → ℤ) :
    nineIncidenceInverse *ᵥ integralAuxiliary (∑ j, a j • integralYangYuClass j) = (9 : ℤ) • a := by
  have h : integralAuxiliary (∑ j, a j • integralYangYuClass j) = auxiliaryIncidence *ᵥ a := by
    funext i
    rw [integralAuxiliary,map_sum]
    change _ = ∑ j, auxiliaryIncidence i j * a j
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul,smul_eq_mul,mul_comm]
    exact congrArg (· * a j) (integralAuxiliary_yangYu i j)
  rw [h,Matrix.mulVec_mulVec,nineIncidenceInverse_mul,Matrix.smul_mulVec,Matrix.one_mulVec]

def recoveredPlaneCoefficients (x : H) (j : Fin 21) : ℤ :=
  (nineIncidenceInverse *ᵥ integralAuxiliary x) j / 9

theorem recover_plane_sum (a : Fin 21 → ℤ) :
    recoveredPlaneCoefficients (∑ j, a j • integralYangYuClass j) = a := by
  funext j
  rw [recoveredPlaneCoefficients,numerator_plane_sum,Pi.smul_apply,smul_eq_mul]
  omega

/-- Reconstruction occurs in integral homology. Both the absence of a
remainder and the absence of a torsion correction are part of the result. -/
theorem integral_hodge_reconstruction (x : H) (hx : integralToOfficial x ∈ diagonalFourClasses cubic) :
    nineIncidenceInverse *ᵥ integralAuxiliary x = (9 : ℤ) • recoveredPlaneCoefficients x ∧
    x = ∑ j, recoveredPlaneCoefficients x j • integralYangYuClass j := by
  obtain ⟨a,rfl,_⟩ := (integral_hodge_iff_unique_planes x).mp hx
  rw [recover_plane_sum,numerator_plane_sum]
  exact ⟨rfl,rfl⟩

end
end OMA.FermatFourfold.Pham
