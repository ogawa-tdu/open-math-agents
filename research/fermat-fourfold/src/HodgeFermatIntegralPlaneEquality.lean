import HodgeFermatPhamAuxiliaryIntersections
import HodgeFermatPhamIntegralRelations
import HodgeFermatPlaneLatticeTorsion

/-! Integral equality for the Fermat cubic fourfold. The 21 fixed plane
classes form an integral basis of the full Griffiths period kernel. -/
namespace OMA.FermatFourfold.Pham
open OMA.HodgeFourCycles OMA.IntegralSingular
noncomputable section

/-- Equality in the original integral singular homology. -/
theorem integral_plane_span_eq_period_kernel :
    integralYangYuSpan = LinearMap.ker integralGriffithsPeriod :=
  (integral_plane_span_eq_iff_torsion_free rationalizedPlaneLattice_eq_top).mpr
    integral_H4_torsion_free

/-- Integral coefficients with no multiplier and no torsion ambiguity. -/
theorem integral_period_zero_iff_unique_planes (x : (standardZ cubic).homology 4) :
    integralGriffithsPeriod x = 0 ↔
      ∃! a : Fin 21 → ℤ, x = ∑ i, a i • integralYangYuClass i := by
  constructor
  · intro hx
    obtain ⟨a,ha,hu⟩ := integral_period_unique_mod_torsion rationalizedPlaneLattice_eq_top x hx
    refine ⟨a,sub_eq_zero.mp (integral_H4_torsion_free _ ha),?_⟩
    intro b hb
    exact hu b ⟨1,one_ne_zero,by rw [← hb,sub_self,smul_zero]⟩
  · rintro ⟨a,rfl,_⟩
    apply LinearMap.mem_ker.mp
    rw [← integral_plane_span_eq_period_kernel]
    exact (Submodule.mem_span_range_iff_exists_fun ℤ).mpr ⟨a,rfl⟩

/-- The integral basis of the period kernel, in the original Yang–Yu order. -/
def integralPeriodKernelBasis :
    Module.Basis (Fin 21) ℤ (LinearMap.ker integralGriffithsPeriod) :=
  (Module.Basis.span integralYangYu_linearIndependent).map
    (LinearEquiv.ofEq _ _ integral_plane_span_eq_period_kernel)

theorem integralPeriodKernelBasis_apply (i : Fin 21) :
    (integralPeriodKernelBasis i).val = integralYangYuClass i := by
  rw [integralPeriodKernelBasis,Module.Basis.map_apply,Module.Basis.span_apply]
  rfl

end
end OMA.FermatFourfold.Pham
