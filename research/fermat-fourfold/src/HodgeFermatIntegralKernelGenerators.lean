import HodgeFermatIntegralPeriodLattice

/-! Integral cycles with zero Griffiths period on the affine and projective Fermat cubic. -/
namespace OMA.FermatFourfold.Pham
open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles OMA.IntegralSingular AffineSkeleton
noncomputable section

private abbrev A := (standardZ lastChart).homology 4
private abbrev B := integralAffinePhamBasis
private abbrev first : Monomial := (0,0,0,0,0)
private abbrev second : Monomial := (1,0,0,0,0)

/-- The integral map induced by inclusion of the affine chart. -/
abbrev compactifyIntegral : A →ₗ[ℤ] (standardZ cubic).homology 4 :=
  (integralFourMap (ContinuousMap.inclusion Infinity.affineIncl)).hom.toIntLinearMap

def affineGriffithsPeriod : A →ₗ[ℤ] ℂ := integralGriffithsPeriod.comp compactifyIntegral

theorem affineGriffithsPeriod_basis (j : Monomial) :
    affineGriffithsPeriod (B j) = monomialValue j * mixedHomologyPeriod phamClass := by
  change mixedHomologyPeriod (integralToOfficial (compactifyIntegral (B j))) = _
  refine (congrArg mixedHomologyPeriod (integral_affine_natural (B j))).trans ?_
  rw [integralAffinePhamBasis_apply, integralToSupported_affineTranslated,
    Infinity.affineCycleMap_compactify, cycleMap_single, residue_translated_pham]

private def exponent (j : Monomial) : ℕ :=
  j.1.val + (j.2.1.val + (j.2.2.1.val + (j.2.2.2.1.val + j.2.2.2.2.val)))

/-- Coordinates of the monomial character on the integral basis 1, ζ. -/
def phamCharacterPair (j : Monomial) : ℤ × ℤ :=
  match exponent j % 3 with
  | 0 => (1,0)
  | 1 => (0,1)
  | _ => (-1,-1)

theorem phamCharacterPair_value (j : Monomial) :
    monomialValue j = ((phamCharacterPair j).1 : ℂ) + ((phamCharacterPair j).2 : ℂ) * cubicRoot := by
  have he : monomialValue j = cubicRoot ^ exponent j := by
    change cubicRoot^j.1.val * (cubicRoot^j.2.1.val * (cubicRoot^j.2.2.1.val *
      (cubicRoot^j.2.2.2.1.val * cubicRoot^j.2.2.2.2.val))) = _
    simp [exponent,pow_add]
  rw [he,← Nat.mod_add_div (exponent j) 3, pow_add, pow_mul, primitive_cubicRoot.pow_eq_one,
    one_pow,mul_one]
  have hlt := Nat.mod_lt (exponent j) (by decide : 0 < 3)
  unfold phamCharacterPair
  interval_cases h : exponent j % 3 <;> norm_num
  linear_combination cubicRoot_character

/-- The thirty monomials distinct from the base Pham cycle and its first rotation. -/
abbrev NonpivotMonomial := {j : Monomial // j ≠ (0,0,0,0,0) ∧ j ≠ (1,0,0,0,0)}

theorem nonpivotMonomial_card : Fintype.card NonpivotMonomial = 30 := by decide

private theorem affine_period_pair (a b : ℤ) : affineGriffithsPeriod (a • B first + b • B second) =
    ((a : ℂ) + (b : ℂ) * cubicRoot) * mixedHomologyPeriod phamClass := by
  rw [map_add,map_zsmul,map_zsmul,affineGriffithsPeriod_basis,affineGriffithsPeriod_basis]
  have h₀ : monomialValue first = 1 := by rw [phamCharacterPair_value]; norm_num [phamCharacterPair,exponent]
  rw [h₀,monomialValue_first]
  simp only [zsmul_eq_mul]
  ring

/-- Remove from a translated Pham cycle its uniquely determined period in the two pivot directions. -/
def correctedAffineClass (j : NonpivotMonomial) : A :=
  B j.val - ((phamCharacterPair j.val).1 • B first + (phamCharacterPair j.val).2 • B second)

theorem correctedAffineClass_zero_period (j : NonpivotMonomial) :
    affineGriffithsPeriod (correctedAffineClass j) = 0 := by
  rw [correctedAffineClass,map_sub,affineGriffithsPeriod_basis,affine_period_pair,
    ← phamCharacterPair_value,sub_self]

private def kernelClass (j : NonpivotMonomial) : LinearMap.ker affineGriffithsPeriod :=
  ⟨correctedAffineClass j,correctedAffineClass_zero_period j⟩

private theorem nonpivot_coord (k j : NonpivotMonomial) :
    B.coord k.val (correctedAffineClass j) = if j = k then 1 else 0 := by
  classical
  have h₀ : first ≠ k.val := Ne.symm k.property.1
  have h₁ : second ≠ k.val := Ne.symm k.property.2
  simp [correctedAffineClass,Module.Basis.coord_apply,Module.Basis.repr_self,Finsupp.single_apply,
    h₀,h₁,Subtype.ext_iff]

private theorem only_pivots {x : A} (hc : ∀ k : NonpivotMonomial, B.coord k.val x = 0) :
    x = B.coord first x • B first + B.coord second x • B second := by
  classical
  apply B.repr.injective
  ext j
  by_cases h₀ : j = first
  · subst j
    simp [Module.Basis.coord_apply,first,second]
  by_cases h₁ : j = second
  · subst j
    simp [Module.Basis.coord_apply,first,second]
  have hz := hc ⟨j,h₀,h₁⟩
  simpa [Module.Basis.coord_apply,Finsupp.single_apply,Ne.symm h₀,Ne.symm h₁] using hz

private theorem zero_of_nonpivot_coords {x : A} (hx : affineGriffithsPeriod x = 0)
    (hc : ∀ k : NonpivotMonomial, B.coord k.val x = 0) : x = 0 := by
  have he := only_pivots hc
  rw [he,affine_period_pair] at hx
  let p := (B.coord first x, B.coord second x)
  have hp : ((p.1 : ℚ),(p.2 : ℚ)) = (0,0) := by
    apply eisenstein_value_injective
    simpa [p] using hx
  have h₀ : B.coord first x = 0 := by
    exact_mod_cast (show ((B.coord first x : ℤ) : ℚ) = 0 from congrArg Prod.fst hp)
  have h₁ : B.coord second x = 0 := by
    exact_mod_cast (show ((B.coord second x : ℤ) : ℚ) = 0 from congrArg Prod.snd hp)
  simpa [h₀,h₁] using he

/-- On the affine integral period kernel the original nonpivot coordinates
give the coefficients in the corrected chamber basis. -/
theorem affine_kernel_expansion (x : A) (hx : affineGriffithsPeriod x = 0) :
    ∑ j : NonpivotMonomial, B.coord j.val x • correctedAffineClass j = x := by
  classical
  apply sub_eq_zero.mp
  apply zero_of_nonpivot_coords
  · simp only [map_sub,map_sum,map_zsmul,correctedAffineClass_zero_period,smul_zero,
      Finset.sum_const_zero,hx,sub_self]
  · intro k
    simp only [map_sub,map_sum,map_zsmul,nonpivot_coord,zsmul_eq_mul,mul_ite,mul_one,mul_zero,
      Finset.sum_ite_eq',Finset.mem_univ,if_true,Int.cast_id,sub_self]

/-- The integral kernel has an explicit basis of thirty corrected Pham cycles. -/
def affinePeriodKernelBasis : Module.Basis NonpivotMonomial ℤ (LinearMap.ker affineGriffithsPeriod) :=
  Module.Basis.mk (v := kernelClass) (by
    classical
    apply Fintype.linearIndependent_iff.mpr
    intro a ha k
    have he := congrArg (fun t : LinearMap.ker affineGriffithsPeriod => B.coord k.val t.val) ha
    simpa only [Submodule.coe_sum,Submodule.coe_smul_of_tower,kernelClass,ZeroMemClass.coe_zero,
      map_sum,map_zsmul,nonpivot_coord,zsmul_eq_mul,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',
      Finset.mem_univ,if_true,Int.cast_id,map_zero] using he) (by
    rintro ⟨x,hx⟩ _
    have he : ∑ j : NonpivotMonomial, B.coord j.val x • kernelClass j = ⟨x,hx⟩ :=
      Subtype.ext (by simpa [kernelClass] using affine_kernel_expansion x hx)
    rw [← he]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,rfl⟩))

theorem affinePeriodKernelBasis_apply (j : NonpivotMonomial) :
    (affinePeriodKernelBasis j).val = correctedAffineClass j :=
  congrArg Subtype.val (Module.Basis.mk_apply _ _ _)

theorem affine_period_kernel_rank : Module.finrank ℤ (LinearMap.ker affineGriffithsPeriod) = 30 :=
  (Module.finrank_eq_card_basis affinePeriodKernelBasis).trans nonpivotMonomial_card

/-- Integrally, a projective class has period zero exactly when it is a sum
of compactified corrected Pham cycles and a class pushed from one fixed plane. -/
theorem integral_period_kernel_generators (x : (standardZ cubic).homology 4) :
    integralGriffithsPeriod x = 0 ↔
      ∃ (a : NonpivotMonomial → ℤ) (p : (standardZ (yangYuPlane 0).carrier).homology 4),
        x = (∑ j, a j • compactifyIntegral (correctedAffineClass j)) +
          integralFourMap (ContinuousMap.inclusion (yangYuPlane 0).carrier_subset_cubic) p := by
  let f := ContinuousMap.inclusion (yangYuPlane 0).carrier_subset_cubic
  have hp (p : (standardZ (yangYuPlane 0).carrier).homology 4) :
      integralGriffithsPeriod (integralFourMap f p) = 0 :=
    (congrArg mixedHomologyPeriod (integralToSupported_natural f p)).trans (period_push_from_plane 0 _)
  constructor
  · intro hx
    obtain ⟨u,p,he⟩ := integral_affine_plane_decomposition (yangYuPlane 0) x
    change x = compactifyIntegral u + integralFourMap f p at he
    rw [he,map_add,hp,add_zero] at hx
    refine ⟨fun j => B.coord j.val u,p,?_⟩
    have hu := congrArg compactifyIntegral (affine_kernel_expansion u hx)
    rw [map_sum] at hu
    simp only [map_zsmul] at hu
    exact he.trans (congrArg (· + integralFourMap f p) hu.symm)
  · rintro ⟨a,p,rfl⟩
    rw [map_add,hp,map_sum]
    have hz (j : NonpivotMonomial) :
        integralGriffithsPeriod (compactifyIntegral (correctedAffineClass j)) = 0 :=
      correctedAffineClass_zero_period j
    simp only [map_zsmul,hz,smul_zero,Finset.sum_const_zero,add_zero]

end
end OMA.FermatFourfold.Pham
