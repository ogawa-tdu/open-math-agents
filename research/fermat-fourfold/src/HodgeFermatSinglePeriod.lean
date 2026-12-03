import HodgeFermatMiddleHodge
import HodgeFermatGriffithsCharacter

/-! The character on the Pham generator determines the rotation of the
Griffiths period on the full rational fourth homology of the cubic. -/
namespace OMA.FermatFourfold.Pham
open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles
noncomputable section

/-- Rotation of one coordinate multiplies the period of every rational
homology class by the primitive cube root. -/
theorem residue_eigen (x : FourHomology cubic) :
    mixedHomologyPeriod (rotateFourHomology x) = cubicRoot * mixedHomologyPeriod x := by
  have he : mixedHomologyPeriod.comp rotateFourHomology = cubicRoot • mixedHomologyPeriod := by
    apply planePhamBasis.ext
    intro i
    rw [planePhamBasis_apply]
    cases i with
    | inl i =>
      have hp := orbitPeriod_yangYu i
      change mixedHomologyPeriod (rotateFourHomology (yangYuClass i)) =
        cubicRoot * mixedHomologyPeriod (yangYuClass i)
      rw [show mixedHomologyPeriod (yangYuClass i) = 0 from congrArg Prod.fst hp,
        show mixedHomologyPeriod (rotateFourHomology (yangYuClass i)) = 0 from congrArg Prod.snd hp,
        mul_zero]
    | inr i =>
      fin_cases i
      · change mixedHomologyPeriod (rotateFourHomology (rotateFourHomology phamClass)) =
          cubicRoot * mixedHomologyPeriod (rotateFourHomology phamClass)
        have hr := congrArg mixedHomologyPeriod phamClass_rotation_relation
        rw [map_add,map_add,map_zero,residue_rotate_pham] at hr
        rw [residue_rotate_pham]
        linear_combination hr - mixedHomologyPeriod phamClass * cubicRoot_character
      · exact residue_rotate_pham
  exact DFunLike.congr_fun he x

/-- The kernel of the single complex period is precisely the rational Hodge subspace. -/
theorem diagonal_eq_single_period_kernel :
    diagonalFourClasses cubic = LinearMap.ker mixedHomologyPeriod := by
  rw [middle_hodge_eq_period_kernel]
  ext x
  change (mixedHomologyPeriod x, mixedHomologyPeriod (rotateFourHomology x)) = (0,0) ↔
    mixedHomologyPeriod x = 0
  rw [residue_eigen x, Prod.mk.injEq]
  exact ⟨And.left, fun hx => ⟨hx, by rw [hx,mul_zero]⟩⟩

/-- An official smooth rational cycle is a Hodge class exactly when its
period against the single pure Griffiths test form vanishes. -/
theorem middle_hodge_iff_single_period (c : fourCycles cubic) (hs : IsSmoothChain c.val) :
    fourCycleClass cubic c ∈ diagonalFourClasses cubic ↔ period griffithsTest c.val = 0 := by
  rw [diagonal_eq_single_period_kernel, LinearMap.mem_ker, griffithsTest_spec.2.1 c hs]

/-- Vanishing of this one integral produces a smooth representative on the
fixed union of twenty-one planes and a bounding chain in the cubic. -/
theorem middle_support_of_single_period (c : fourCycles cubic) (hs : IsSmoothChain c.val)
    (hp : period griffithsTest c.val = 0) :
    ∃ a : Chain 4 (HSpace 5), ChainIn yangYuSupport a ∧ IsSmoothChain a ∧ IsCycle a ∧
      ∃ b : Chain 5 (HSpace 5), ChainIn cubic b ∧ boundary 4 b = c.val - a := by
  have hz := (middle_hodge_iff_single_period c hs).2 hp
  obtain ⟨h₁,h₂⟩ := (middle_hodge_iff_two_periods c hs).1 hz
  exact middle_support_of_two_periods c hs h₁ h₂

end
end OMA.FermatFourfold.Pham
