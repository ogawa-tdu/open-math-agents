import HodgeFermatIntegralPlaneEquality
import HodgeFermatSinglePeriod

/-! The twenty differences of Yang–Yu planes form an integral basis of the
primitive middle Hodge lattice of the Fermat cubic fourfold. -/
namespace OMA.FermatFourfold.Pham
open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles OMA.IntegralSingular
noncomputable section

/-- Integral fourth homology classes whose rationalizations are primitive Hodge classes. -/
def integralPrimitiveHodge : Submodule ℤ ((standardZ cubic).homology 4) :=
  ((primitiveFourClasses cubic hyperplaneCap).restrictScalars ℤ).comap integralToOfficial

theorem integralPrimitiveHodge_iff (x : (standardZ cubic).homology 4) :
    x ∈ integralPrimitiveHodge ↔
      integralGriffithsPeriod x = 0 ∧ geometricDegree (integralToOfficial x) = 0 := by
  change (integralToOfficial x ∈ diagonalFourClasses cubic ∧ hyperplaneCap (integralToOfficial x) = 0) ↔ _
  have hp : integralToOfficial x ∈ diagonalFourClasses cubic ↔ integralGriffithsPeriod x = 0 := by
    rw [diagonal_eq_single_period_kernel]
    rfl
  have hc (h : integralToOfficial x ∈ diagonalFourClasses cubic) :=
    hyperplaneCap_eq_zero_iff (middle_hodge_eq_plane_span ▸ h)
  exact ⟨fun ⟨h,k⟩ => ⟨hp.mp h,(hc h).mp k⟩,fun ⟨h,k⟩ => ⟨hp.mpr h,(hc (hp.mpr h)).mpr k⟩⟩

private abbrev diff (i : Fin 20) := integralYangYuClass i.castSucc - integralYangYuClass (Fin.last 20)

private theorem diff_independent : LinearIndependent ℤ diff := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro a ha i
  let weights : Fin 21 → ℤ := Fin.snoc (α := fun _ => ℤ) a (-(∑ j, a j))
  have hw : ∑ j, weights j • integralYangYuClass j = 0 := by
    rw [Fin.sum_univ_castSucc]
    simp only [weights,Fin.snoc_castSucc,Fin.snoc_last,neg_smul,Finset.sum_smul]
    simp only [diff,smul_sub,Finset.sum_sub_distrib] at ha
    simpa only [sub_eq_add_neg] using ha
  have hi := Fintype.linearIndependent_iff.mp integralYangYu_linearIndependent weights hw i.castSucc
  simpa [weights] using hi

theorem integral_primitive_difference_span : Submodule.span ℤ (Set.range diff) = integralPrimitiveHodge := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change integralToOfficial (integralYangYuClass i.castSucc - integralYangYuClass (Fin.last 20)) ∈
      primitiveFourClasses cubic hyperplaneCap
    rw [map_sub, integralToOfficial_yangYu, integralToOfficial_yangYu]
    exact yangYu_difference_primitive _ _
  · intro x hx
    obtain ⟨hp,hd⟩ := (integralPrimitiveHodge_iff x).mp hx
    obtain ⟨a,ha,_⟩ := (integral_period_zero_iff_unique_planes x).mp hp
    have hs : ∑ i, a i = 0 := by
      rw [ha,map_sum,map_sum] at hd
      simp only [map_zsmul,integralToOfficial_yangYu,geometricDegree_yangYu,zsmul_eq_mul,mul_one] at hd
      exact_mod_cast hd
    rw [Fin.sum_univ_castSucc] at hs
    have hl : a (Fin.last 20) = -(∑ i : Fin 20, a i.castSucc) := by omega
    apply (Submodule.mem_span_range_iff_exists_fun ℤ).mpr
    refine ⟨fun i => a i.castSucc,?_⟩
    rw [ha]
    conv_rhs => rw [Fin.sum_univ_castSucc]
    simp only [diff,smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul]
    rw [hl,neg_smul,sub_eq_add_neg]

/-- The integral primitive Hodge lattice has the twenty oriented differences
from the final Yang–Yu plane as a basis. -/
def integralPrimitiveHodgeBasis : Module.Basis (Fin 20) ℤ integralPrimitiveHodge :=
  (Module.Basis.span diff_independent).map (LinearEquiv.ofEq _ _ integral_primitive_difference_span)

theorem integralPrimitiveHodgeBasis_apply (i : Fin 20) :
    (integralPrimitiveHodgeBasis i).val = integralYangYuClass i.castSucc - integralYangYuClass (Fin.last 20) := by
  rw [integralPrimitiveHodgeBasis,Module.Basis.map_apply,Module.Basis.span_apply]
  rfl

theorem integralPrimitiveHodge_finrank : Module.finrank ℤ integralPrimitiveHodge = 20 := by
  simpa using Module.finrank_eq_card_basis integralPrimitiveHodgeBasis

end
end OMA.FermatFourfold.Pham
