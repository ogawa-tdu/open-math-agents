import HodgeFermatIntegralPlaneGenerator
import HodgeFermatIntegralPlaneSaturation
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.Dimension.Torsion.Finite

/-! The remaining integral discrepancy between the planes and the period kernel is finite. -/
namespace OMA.FermatFourfold.Pham
open OMA.S_wp_hodge_conjecture OMA.IntegralSingular
noncomputable section

private abbrev K := LinearMap.ker integralGriffithsPeriod

theorem integral_period_kernel_finitely_generated : Module.Finite ℤ K := by
  classical
  let v : Option NonpivotMonomial → (standardZ cubic).homology 4
    | none => integralYangYuClass 0
    | some j => compactifyIntegral (correctedAffineClass j)
  have he : Submodule.span ℤ (Set.range v) = K := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨_ | j,rfl⟩
      · exact integralYangYuSpan_le_periodKernel (Submodule.subset_span ⟨0,rfl⟩)
      · exact correctedAffineClass_zero_period j
    · intro x hx
      obtain ⟨a,n,rfl⟩ := (integral_kernel_iff_named_generators x).mp hx
      apply Submodule.add_mem
      · exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨some j,rfl⟩)
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨none,rfl⟩)
  apply Module.Finite.of_fg
  rw [← he]
  exact Submodule.fg_span (Set.finite_range v)

/-- The quotient is formed inside the integral homology kernel, before any change of coefficients. -/
def planeSpanInPeriodKernel : Submodule ℤ K := integralYangYuSpan.comap K.subtype

theorem integral_period_plane_quotient_torsion : Module.IsTorsion ℤ (K ⧸ planeSpanInPeriodKernel) := by
  intro y
  obtain ⟨x,rfl⟩ := planeSpanInPeriodKernel.mkQ_surjective y
  obtain ⟨m,hm,hx⟩ := (integral_period_zero_iff_multiple_in_plane_span x.val).mp x.property
  refine ⟨⟨m,mem_nonZeroDivisors_iff_ne_zero.mpr hm⟩,?_⟩
  change m • planeSpanInPeriodKernel.mkQ x = 0
  rw [← map_smul]
  exact (Submodule.Quotient.mk_eq_zero _).mpr hx

theorem integral_period_plane_quotient_finite : Finite (K ⧸ planeSpanInPeriodKernel) := by
  let _ := integral_period_kernel_finitely_generated
  exact Module.finite_of_fg_torsion _ integral_period_plane_quotient_torsion

theorem integral_period_kernel_rank : Module.finrank ℤ K = 21 := by
  let _ := integral_period_kernel_finitely_generated
  have h := planeSpanInPeriodKernel.finrank_quotient_add_finrank
  rw [integral_period_plane_quotient_torsion.finrank_eq_zero, zero_add] at h
  exact h.symm.trans ((Submodule.comapSubtypeEquivOfLe integralYangYuSpan_le_periodKernel).finrank_eq.trans
    integralYangYuSpan_finrank)

/-- Deciding saturation integrally reduces to membership for thirty specific compact cycles. -/
theorem integral_plane_span_eq_iff_corrected_cycles :
    integralYangYuSpan = K ↔
      ∀ j : NonpivotMonomial, compactifyIntegral (correctedAffineClass j) ∈ integralYangYuSpan := by
  constructor
  · intro h j
    rw [h]
    exact correctedAffineClass_zero_period j
  · intro h
    apply le_antisymm integralYangYuSpan_le_periodKernel
    intro x hx
    obtain ⟨a,n,rfl⟩ := (integral_kernel_iff_named_generators x).mp hx
    exact integralYangYuSpan.add_mem (integralYangYuSpan.sum_mem fun j _ =>
      integralYangYuSpan.smul_mem (a j) (h j))
      (integralYangYuSpan.smul_mem n (Submodule.subset_span ⟨0,rfl⟩))

end
end OMA.FermatFourfold.Pham
