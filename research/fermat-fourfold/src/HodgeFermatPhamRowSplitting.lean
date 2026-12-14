import HodgeFermatPhamCompleteRows

/-! Two actual plane intersection numbers split the two ordered integral
Pham classes off the full middle homology of the Fermat cubic fourfold. -/
namespace OMA.FermatFourfold.Pham
open OMA.HodgeFourCycles OMA.IntegralSingular
noncomputable section

private abbrev IntegralH4 := (standardZ cubic).homology 4

/-- The evaluations on planes 11 and 6 (zero-based), in that order. -/
def dsRowCoordinates : IntegralH4 →ₗ[ℤ] ℤ × ℤ :=
  (integralPlaneEvaluation (yangYuPlane 11)).prod (integralPlaneEvaluation (yangYuPlane 6))

/-- Realize two integer coordinates by the base and rotated integral cycles. -/
def dsRowCombination : (ℤ × ℤ) →ₗ[ℤ] IntegralH4 :=
  (LinearMap.fst ℤ ℤ ℤ).smulRight (integralDsOrderedClass false) +
  (LinearMap.snd ℤ ℤ ℤ).smulRight (integralDsOrderedClass true)

private theorem coordinates_lifts :
    dsRowCoordinates (integralDsOrderedClass false) = (1,0) ∧
    dsRowCoordinates (integralDsOrderedClass true) = (0,1) := by
  constructor <;> apply Prod.ext
  all_goals
    change integralPlaneEvaluation _ _ = _
    rw [dsOrdered_integral_intersection]
    decide

theorem dsRowCoordinates_combination (z : ℤ × ℤ) : dsRowCoordinates (dsRowCombination z) = z := by
  obtain ⟨a,b⟩ := z
  change dsRowCoordinates (a • integralDsOrderedClass false + b • integralDsOrderedClass true) = (a,b)
  rw [map_add,map_smul,map_smul,coordinates_lifts.1,coordinates_lifts.2]
  ext <;> simp

/-- The two specified integral cycles give a direct summand of the genuine
integral fourth homology, with complement cut out by both plane tests. -/
def dsRowSplitting : IntegralH4 ≃ₗ[ℤ] (ℤ × ℤ) × LinearMap.ker dsRowCoordinates where
  toFun x := (dsRowCoordinates x,⟨x - dsRowCombination (dsRowCoordinates x), by
    change dsRowCoordinates (x - dsRowCombination (dsRowCoordinates x)) = 0
    rw [map_sub,dsRowCoordinates_combination,sub_self]⟩)
  invFun z := dsRowCombination z.1 + z.2.val
  left_inv x := by dsimp; abel
  right_inv := by
    rintro ⟨u,⟨k,hk⟩⟩
    change dsRowCoordinates k = 0 at hk
    apply Prod.ext
    · change dsRowCoordinates (dsRowCombination u + k) = u
      rw [map_add,dsRowCoordinates_combination,hk,add_zero]
    · apply Subtype.ext
      change dsRowCombination u + k - dsRowCombination (dsRowCoordinates (dsRowCombination u + k)) = k
      rw [map_add,dsRowCoordinates_combination,hk,add_zero]; abel
  map_add' x y := by
    apply Prod.ext
    · exact dsRowCoordinates.map_add x y
    · apply Subtype.ext
      change x+y - dsRowCombination (dsRowCoordinates (x+y)) =
        (x-dsRowCombination (dsRowCoordinates x)) + (y-dsRowCombination (dsRowCoordinates y))
      rw [map_add,map_add]; abel
  map_smul' m x := by
    apply Prod.ext
    · exact dsRowCoordinates.map_smul m x
    · apply Subtype.ext
      change m • x - dsRowCombination (dsRowCoordinates (m • x)) = m • (x-dsRowCombination (dsRowCoordinates x))
      rw [map_smul,map_smul,smul_sub]

theorem dsRowSplitting_combination (z : ℤ × ℤ) : dsRowSplitting (dsRowCombination z) = (z,0) := by
  apply Prod.ext
  · exact dsRowCoordinates_combination z
  · apply Subtype.ext
    change dsRowCombination z - dsRowCombination (dsRowCoordinates (dsRowCombination z)) = 0
    rw [dsRowCoordinates_combination,sub_self]

private theorem official_combination (a b : ℤ) :
    integralToOfficial (dsRowCombination (a,b)) = a • dsOrderedClass false + b • dsOrderedClass true := by
  change integralToOfficial (a • integralDsOrderedClass false + b • integralDsOrderedClass true) = _
  rw [map_add,map_smul,map_smul,integralToOfficial_dsOrdered,integralToOfficial_dsOrdered]

private theorem coordinates_of_official_eq {x y : IntegralH4} (h : integralToOfficial x = integralToOfficial y) :
    dsRowCoordinates x = dsRowCoordinates y := by
  have eqn (i : Fin 21) : integralPlaneEvaluation (yangYuPlane i) x =
      integralPlaneEvaluation (yangYuPlane i) y := by
    apply Int.cast_injective (α := ℚ)
    rw [integralPlaneEvaluation_cast,integralPlaneEvaluation_cast,h]
  exact Prod.ext (eqn 11) (eqn 6)

/-- A combination is divisible by an integer in the image of integral homology
exactly when both of its displayed coordinates are divisible by that integer. -/
theorem dsRow_divisibility_iff (m a b : ℤ) :
    (∃ y : IntegralH4, integralToOfficial (m • y) = a • dsOrderedClass false + b • dsOrderedClass true) ↔
      m ∣ a ∧ m ∣ b := by
  constructor
  · rintro ⟨y,he⟩
    have h := coordinates_of_official_eq (he.trans (official_combination a b).symm)
    rw [map_smul,dsRowCoordinates_combination] at h
    exact ⟨⟨(dsRowCoordinates y).1,by simpa [zsmul_eq_mul] using (congrArg Prod.fst h).symm⟩,
      ⟨(dsRowCoordinates y).2,by simpa [zsmul_eq_mul] using (congrArg Prod.snd h).symm⟩⟩
  · rintro ⟨⟨u,rfl⟩,⟨v,rfl⟩⟩
    refine ⟨dsRowCombination (u,v),?_⟩
    rw [← dsRowCombination.map_smul,← official_combination]
    congr 2

/-- A coprime pair of multiplicities gives a primitive class even after
comparing arbitrary integral lifts in rational homology. -/
theorem dsRow_primitive_of_coprime (a b : ℤ) (hab : IsCoprime a b) (m : ℤ) (y : IntegralH4)
    (hy : integralToOfficial (m • y) = a • dsOrderedClass false + b • dsOrderedClass true) : IsUnit m := by
  obtain ⟨ha,hb⟩ := (dsRow_divisibility_iff m a b).mp ⟨y,hy⟩
  obtain ⟨u,v,huv⟩ := hab
  apply isUnit_of_dvd_one
  rw [← huv]
  exact dvd_add (dvd_mul_of_dvd_right ha u) (dvd_mul_of_dvd_right hb v)

end
end OMA.FermatFourfold.Pham
