import HodgeFermatIntegralPlaneClasses
import HodgeFermatSinglePeriod

/-! The saturation of the 21 plane classes in integral projective homology. -/
namespace OMA.FermatFourfold.Pham
open OMA.HodgeFourCycles OMA.IntegralChains OMA.IntegralSingular
noncomputable section

private theorem torsion_of_zero {E : Type} [TopologicalSpace E] (u : intH4 E) (hu : ratClass u = 0) :
    ∃ d : ℤ, d ≠ 0 ∧ d • u = 0 := by
  apply OMA.SegreAllDegrees.torsion_of_rat_zero E 4 u
  obtain ⟨c,rfl⟩ := (LinearMap.range (intBoundary4 E)).mkQ_surjective u
  rw [ratClass_mk] at hu
  obtain ⟨b,_,hb⟩ := (mem_fourBoundaries _).mp ((Submodule.Quotient.mk_eq_zero _).mp hu)
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  exact ⟨b,Subtype.ext hb⟩

/-- Passage from integral singular homology to the official rational
homology has precisely the torsion subgroup as its kernel. -/
theorem integralToSupported_zero_iff_torsion {E : Type} [TopologicalSpace E] (X : Set E)
    (x : (standardZ X).homology 4) :
    integralToSupported X x = 0 ↔ ∃ d : ℤ, d ≠ 0 ∧ d • x = 0 := by
  constructor
  · intro hx
    let u := (integralHomologyEquiv X).symm x
    let e := fourHomologyOfHomeomorph (X := (Set.univ : Set X)) (Y := X) (Homeomorph.Set.univ X)
    change e (ratClass u) = 0 at hx
    obtain ⟨d,hd,hu⟩ := torsion_of_zero u (e.injective (hx.trans (map_zero e).symm))
    refine ⟨d,hd,?_⟩
    simpa only [map_zsmul,u,AddEquiv.apply_symm_apply,map_zero] using congrArg (integralHomologyEquiv X) hu
  · rintro ⟨d,hd,h⟩
    have e := congrArg (integralToSupported X) h
    rw [map_smul,map_zero,← Int.cast_smul_eq_zsmul ℚ] at e
    exact (smul_eq_zero.mp e).resolve_left (by exact_mod_cast hd)

private theorem clear_plane_coordinates (x : (standardZ cubic).homology 4)
    (hx : integralToOfficial x ∈ Submodule.span ℚ (Set.range yangYuClass)) :
    ∃ (d : ℤ) (z : (standardZ cubic).homology 4),
      d ≠ 0 ∧ z ∈ integralYangYuSpan ∧ integralToOfficial z = d • integralToOfficial x := by
  obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hx
  obtain ⟨d,hd⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors ℤ) Finset.univ a
  let b (i : Fin 21) : ℤ := (hd i (Finset.mem_univ i)).choose
  have hb (i : Fin 21) : (b i : ℚ) = (d.val : ℚ) * a i := by
    simpa [b,zsmul_eq_mul] using (hd i (Finset.mem_univ i)).choose_spec
  refine ⟨d.val,∑ i, b i • integralYangYuClass i,mem_nonZeroDivisors_iff_ne_zero.mp d.property,?_,?_⟩
  · exact integralYangYuSpan.sum_mem fun i _ => integralYangYuSpan.smul_mem (b i) (Submodule.subset_span ⟨i,rfl⟩)
  · rw [← ha,← Int.cast_smul_eq_zsmul ℚ,Finset.smul_sum,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul,integralToOfficial_yangYu,← Int.cast_smul_eq_zsmul ℚ,hb,smul_smul]

/-- A projective integral class has zero Griffiths period exactly when
some nonzero integer multiple is an integral combination of the 21 planes. -/
theorem integral_period_zero_iff_multiple_in_plane_span (x : (standardZ cubic).homology 4) :
    integralGriffithsPeriod x = 0 ↔ ∃ m : ℤ, m ≠ 0 ∧ m • x ∈ integralYangYuSpan := by
  constructor
  · intro hx
    have hr : integralToOfficial x ∈ Submodule.span ℚ (Set.range yangYuClass) := by
      rw [← middle_hodge_eq_plane_span,diagonal_eq_single_period_kernel]
      exact hx
    obtain ⟨d,z,hd,hz,hq⟩ := clear_plane_coordinates x hr
    have hzero : integralToOfficial (d • x - z) = 0 := by rw [map_sub,map_smul,hq,sub_self]
    obtain ⟨k,hk,he⟩ := (integralToSupported_zero_iff_torsion cubic _).mp hzero
    rw [smul_sub,smul_smul,sub_eq_zero] at he
    exact ⟨k*d,mul_ne_zero hk hd,he ▸ integralYangYuSpan.smul_mem k hz⟩
  · rintro ⟨m,hm,hx⟩
    have he : integralGriffithsPeriod (m • x) = 0 := integralYangYuSpan_le_periodKernel hx
    rw [map_smul,zsmul_eq_mul] at he
    exact (mul_eq_zero.mp he).resolve_left (by exact_mod_cast hm)

end
end OMA.FermatFourfold.Pham
