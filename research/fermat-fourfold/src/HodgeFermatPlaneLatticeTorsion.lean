import HodgeFermatPlaneLatticeCongruences
import HodgeFermatIntegralPlaneQuotient

/-! Integral plane coordinates and the torsion subgroup after saturation in
the image of integral homology in rational homology. -/
namespace OMA.FermatFourfold.Pham
open OMA.HodgeFourCycles OMA.IntegralSingular
noncomputable section

private abbrev IntegralH4 := (standardZ cubic).homology 4
private abbrev K := LinearMap.ker integralGriffithsPeriod
private abbrev T := LinearMap.ker integralToOfficial
private abbrev Coords := Fin 21 → ℤ

private def planeSum : Coords →ₗ[ℤ] IntegralH4 :=
  ∑ i, (LinearMap.proj i : Coords →ₗ[ℤ] ℤ).smulRight (integralYangYuClass i)

private theorem planeSum_apply (a : Coords) : planeSum a = ∑ i, a i • integralYangYuClass i := by
  simp [planeSum,LinearMap.sum_apply]

private theorem planeSum_mem (a : Coords) : planeSum a ∈ integralYangYuSpan := by
  rw [planeSum_apply]
  exact integralYangYuSpan.sum_mem fun i _ =>
    integralYangYuSpan.smul_mem (a i) (Submodule.subset_span ⟨i,rfl⟩)

private theorem planeSum_injective_official : Function.Injective (fun a => integralToOfficial (planeSum a)) := by
  intro a b he
  change integralToOfficial (planeSum a) = integralToOfficial (planeSum b) at he
  have hz : integralToOfficial (planeSum (a-b)) = 0 := by rw [map_sub,map_sub,he,sub_self]
  rw [planeSum_apply,map_sum] at hz
  simp only [map_smul,integralToOfficial_yangYu] at hz
  have hq : ∑ j, (((a-b) j : ℤ) : ℚ) • yangYuClass j = 0 := by
    simpa only [Int.cast_smul_eq_zsmul] using hz
  funext i
  have h : (a-b) i = 0 := by exact_mod_cast Fintype.linearIndependent_iff.mp yangYu_linearIndependent _ hq i
  exact sub_eq_zero.mp h

private theorem exists_coefficients (h : rationalizedPlaneLattice = ⊤) (x : K) :
    ∃ a : Coords, integralToOfficial (planeSum a) = integralToOfficial x.val := by
  let q : rationalizedPeriodKernel := ⟨_,x.val,x.property,rfl⟩
  have hq : q ∈ rationalizedPlaneLattice := h ▸ Submodule.mem_top
  obtain ⟨y,hy,ey⟩ := hq
  obtain ⟨a,ea⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hy
  exact ⟨a,(congrArg integralToOfficial ((planeSum_apply a).trans ea)).trans ey⟩

private theorem torsion_in_period {x : IntegralH4} (hx : integralToOfficial x = 0) : x ∈ K := by
  change mixedHomologyPeriod (integralToOfficial x) = 0
  rw [hx,map_zero]

private def sumWithTorsion : (Coords × T) →ₗ[ℤ] K where
  toFun z := ⟨planeSum z.1 + z.2.val,K.add_mem (integralYangYuSpan_le_periodKernel (planeSum_mem _))
    (torsion_in_period z.2.property)⟩
  map_add' x y := by
    apply Subtype.ext
    change planeSum (x.1+y.1) + (x.2.val+y.2.val) = (planeSum x.1+x.2.val) + (planeSum y.1+y.2.val)
    rw [map_add]; abel
  map_smul' m x := by
    apply Subtype.ext
    change planeSum (m • x.1) + m • x.2.val = m • (planeSum x.1 + x.2.val)
    rw [map_smul,smul_add]

private theorem sumWithTorsion_official (z : Coords × T) :
    integralToOfficial (sumWithTorsion z).val = integralToOfficial (planeSum z.1) := by
  change integralToOfficial (planeSum z.1 + z.2.val) = _
  rw [map_add,show integralToOfficial z.2.val = 0 from z.2.property,add_zero]

private theorem sumWithTorsion_injective : Function.Injective sumWithTorsion := by
  intro a b he
  have hq := congrArg (fun z : K => integralToOfficial z.val) he
  change integralToOfficial (sumWithTorsion a).val = integralToOfficial (sumWithTorsion b).val at hq
  rw [sumWithTorsion_official,sumWithTorsion_official] at hq
  have hc := planeSum_injective_official hq
  apply Prod.ext hc
  apply Subtype.ext
  have h := congrArg Subtype.val he
  change planeSum a.1 + a.2.val = planeSum b.1 + b.2.val at h
  rw [hc] at h
  exact add_left_cancel h

/-- Plane coefficients and the kernel of rationalization give a direct product
decomposition of the integral period kernel when the rationalized lattice is full. -/
def integralPeriodKernel_decomposition (h : rationalizedPlaneLattice = ⊤) :
    LinearMap.ker integralGriffithsPeriod ≃ₗ[ℤ] (Fin 21 → ℤ) × LinearMap.ker integralToOfficial :=
  (LinearEquiv.ofBijective sumWithTorsion ⟨sumWithTorsion_injective, by
    intro x
    obtain ⟨a,ea⟩ := exists_coefficients h x
    let t : T := ⟨x.val-planeSum a,by change integralToOfficial (x.val-planeSum a) = 0; rw [map_sub,ea,sub_self]⟩
    refine ⟨(a,t),Subtype.ext ?_⟩
    change planeSum a + (x.val - planeSum a) = x.val
    abel⟩).symm

theorem integralPeriodKernel_decomposition_symm_apply (h : rationalizedPlaneLattice = ⊤)
    (a : Fin 21 → ℤ) (t : LinearMap.ker integralToOfficial) :
    ((integralPeriodKernel_decomposition h).symm (a,t)).val = (∑ i, a i • integralYangYuClass i) + t.val := by
  change planeSum a + t.val = _
  rw [planeSum_apply]

/-- Every zero-period integral class has a unique integral plane coefficient
vector whose subtraction leaves a torsion class in actual integral homology. -/
theorem integral_period_unique_mod_torsion (h : rationalizedPlaneLattice = ⊤) (x : IntegralH4)
    (hx : integralGriffithsPeriod x = 0) :
    ∃! a : Fin 21 → ℤ, ∃ m : ℤ, m ≠ 0 ∧ m • (x - ∑ i, a i • integralYangYuClass i) = 0 := by
  obtain ⟨a,ea⟩ := exists_coefficients h ⟨x,hx⟩
  refine ⟨a,?_,?_⟩
  · apply (integralToSupported_zero_iff_torsion cubic _).mp
    change integralToOfficial (x - ∑ i, a i • integralYangYuClass i) = 0
    rw [← planeSum_apply,map_sub,ea,sub_self]
  · intro b hb
    have hz := (integralToSupported_zero_iff_torsion cubic _).mpr hb
    change integralToOfficial (x - ∑ i, b i • integralYangYuClass i) = 0 at hz
    rw [← planeSum_apply,map_sub] at hz
    exact planeSum_injective_official ((sub_eq_zero.mp hz).symm.trans ea.symm)

/-- Exact equality before rationalization is equivalent to torsion-freeness of
the whole integral fourth homology; every torsion class has zero period. -/
theorem integral_plane_span_eq_iff_torsion_free (h : rationalizedPlaneLattice = ⊤) :
    integralYangYuSpan = LinearMap.ker integralGriffithsPeriod ↔
      ∀ x : IntegralH4, (∃ m : ℤ, m ≠ 0 ∧ m • x = 0) → x = 0 := by
  constructor
  · intro eqL x hx
    have hz := (integralToSupported_zero_iff_torsion cubic x).mpr hx
    change integralToOfficial x = 0 at hz
    have hm : x ∈ integralYangYuSpan := eqL ▸ torsion_in_period hz
    obtain ⟨a,ea⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hm
    have he : planeSum a = x := (planeSum_apply a).trans ea
    have ha : a = 0 := planeSum_injective_official (by
      change integralToOfficial (planeSum a) = integralToOfficial (planeSum 0)
      rw [he,hz,map_zero,map_zero])
    simpa only [ha,map_zero] using he.symm
  · intro hT
    apply le_antisymm integralYangYuSpan_le_periodKernel
    intro x hx
    obtain ⟨a,ha,_⟩ := integral_period_unique_mod_torsion h x hx
    rw [sub_eq_zero.mp (hT _ ha),← planeSum_apply]
    exact planeSum_mem a

end
end OMA.FermatFourfold.Pham
