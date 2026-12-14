import HodgeFermatIntegralPlaneEquality

/-! An integral basis from the 21 plane classes and two Pham period generators. -/
namespace OMA.FermatFourfold.Pham
open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles OMA.IntegralSingular
noncomputable section

private abbrev Middle := (standardZ cubic).homology 4

private def fullFamily : Fin 21 ⊕ Bool → Middle
  | .inl i => integralYangYuClass i
  | .inr false => integralPhamClass
  | .inr true => integralTranslatedClass (unitMonomial 0)

private theorem full_sum (a : Fin 21 ⊕ Bool → ℤ) :
    ∑ j, a j • fullFamily j =
      (∑ i, a (.inl i) • integralYangYuClass i) +
        (a (.inr false) • integralPhamClass +
          a (.inr true) • integralTranslatedClass (unitMonomial 0)) := by
  rw [Fintype.sum_sum_type]
  simp [fullFamily, add_comm]

private theorem fullFamily_independent : LinearIndependent ℤ fullFamily := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro a ha j
  rw [full_sum] at ha
  have hplanes : integralGriffithsPeriod (∑ i, a (.inl i) • integralYangYuClass i) = 0 :=
    integralYangYuSpan_le_periodKernel (integralYangYuSpan.sum_mem fun i _ =>
      integralYangYuSpan.smul_mem _ (Submodule.subset_span ⟨i,rfl⟩))
  have hperiod := congrArg integralGriffithsPeriod ha
  rw [map_add, hplanes, zero_add, integral_period_pair, map_zero] at hperiod
  have hp : ((a (.inr false) : ℚ), (a (.inr true) : ℚ)) = (0,0) := by
    apply eisenstein_value_injective
    simpa using hperiod
  have hf : a (.inr false) = 0 := by
    exact_mod_cast (show (a (.inr false) : ℚ) = 0 from congrArg Prod.fst hp)
  have ht : a (.inr true) = 0 := by
    exact_mod_cast (show (a (.inr true) : ℚ) = 0 from congrArg Prod.snd hp)
  cases j with
  | inl i =>
    exact Fintype.linearIndependent_iff.mp integralYangYu_linearIndependent _
      (by simpa [hf,ht] using ha) i
  | inr b => cases b <;> assumption

private theorem fullFamily_spans : ⊤ ≤ Submodule.span ℤ (Set.range fullFamily) := by
  let S := Submodule.span ℤ (Set.range fullFamily)
  have hplanes : integralYangYuSpan ≤ S := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Submodule.subset_span ⟨.inl i,rfl⟩
  intro x _
  obtain ⟨a,b,hab⟩ := (integral_period_image_iff (integralGriffithsPeriod x)).mp ⟨x,rfl⟩
  let y := a • integralPhamClass + b • integralTranslatedClass (unitMonomial 0)
  have hy : y ∈ S := S.add_mem (S.smul_mem a (Submodule.subset_span ⟨.inr false,rfl⟩))
    (S.smul_mem b (Submodule.subset_span ⟨.inr true,rfl⟩))
  have hdiff : x-y ∈ integralYangYuSpan := by
    rw [integral_plane_span_eq_period_kernel, LinearMap.mem_ker, map_sub, sub_eq_zero]
    exact hab.trans (integral_period_pair a b).symm
  exact (sub_add_cancel x y) ▸ S.add_mem (hplanes hdiff) hy

/-- An integral basis of the projective cubic fourfold's middle singular homology.
The two Pham cycles have periods equal to the basic period and its cubic-root multiple. -/
def integralFullBasis : Module.Basis (Fin 21 ⊕ Bool) ℤ ((standardZ cubic).homology 4) :=
  Module.Basis.mk fullFamily_independent fullFamily_spans

@[simp] theorem integralFullBasis_inl (i : Fin 21) :
    integralFullBasis (.inl i) = integralYangYuClass i :=
  Module.Basis.mk_apply _ _ _

@[simp] theorem integralFullBasis_base :
    integralFullBasis (.inr false) = integralPhamClass :=
  Module.Basis.mk_apply _ _ _

@[simp] theorem integralFullBasis_rotated :
    integralFullBasis (.inr true) = integralTranslatedClass (unitMonomial 0) :=
  Module.Basis.mk_apply _ _ _

theorem integral_full_finrank : Module.finrank ℤ ((standardZ cubic).homology 4) = 23 := by
  simpa using Module.finrank_eq_card_basis integralFullBasis

end
end OMA.FermatFourfold.Pham
