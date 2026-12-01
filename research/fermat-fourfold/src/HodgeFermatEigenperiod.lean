import HodgeFermatPeriodAction

/-! # Descent of a smooth period and projection onto a cubic character

The official four-cycle quotient allows continuous bounding chains. Only their
smooth boundaries have to be tested in order to extend a smooth period to the
whole quotient. Averaging an extension gives the cubic character on all classes.
-/

namespace OMA.FermatFourfold

open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles

noncomputable section

namespace Eigenperiod

/-- The Stokes condition needed for descent, allowing any supported continuous
five-chain as long as its boundary is smooth. -/
def VanishesOnSmoothBoundaries {n : ℕ} (X : Set (HSpace n)) (ω : AmbientForm (HSpace n) 4) : Prop :=
  ∀ b : Chain 5 (HSpace n), ChainIn X b → IsSmoothChain (boundary 4 b) → period ω (boundary 4 b) = 0

private def smoothCycles {n : ℕ} (X : Set (HSpace n)) : Submodule ℚ (fourCycles X) :=
  (smoothChains n 4).comap (fourCycles X).subtype

private def smoothClass {n : ℕ} (X : Set (HSpace n)) :
    smoothCycles X →ₗ[ℚ] FourHomology X := (fourCycleClass X).comp (smoothCycles X).subtype

private def smoothIntegral {n : ℕ} (X : Set (HSpace n)) (ω : AmbientForm (HSpace n) 4) :
    smoothCycles X →ₗ[ℚ] ℂ := (periodLinear ω).comp ((fourCycles X).subtype.comp (smoothCycles X).subtype)

private theorem ker_le {n : ℕ} {X : Set (HSpace n)} {ω : AmbientForm (HSpace n) 4}
    (h : VanishesOnSmoothBoundaries X ω) :
    LinearMap.ker (smoothClass X) ≤ LinearMap.ker (smoothIntegral X ω) := by
  intro c hc
  have hz : fourCycleClass X c.val = fourCycleClass X 0 := by
    rw [map_zero]; exact hc
  obtain ⟨b, hb, he⟩ := (fourCycleClass_eq_iff _ _).mp hz
  have he' : boundary 4 b = c.val.val := by simpa using he
  change periodLinear ω c.val.val = 0
  rw [periodLinear_apply, ← he']
  exact h b hb (he'.symm ▸ c.property)

private def factorExtend {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    (f : V →ₗ[ℚ] W) (I : V →ₗ[ℚ] ℂ) (h : LinearMap.ker f ≤ LinearMap.ker I) : W →ₗ[ℚ] ℂ :=
  (((LinearMap.ker f).liftQ I h).comp f.quotKerEquivRange.symm.toLinearMap).comp
    (LinearMap.range f).subtype.leftInverse

private theorem factorExtend_apply {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    (f : V →ₗ[ℚ] W) (I : V →ₗ[ℚ] ℂ) (h : LinearMap.ker f ≤ LinearMap.ker I) (x : V) :
    factorExtend f I h (f x) = I x := by
  let y : LinearMap.range f := ⟨f x,x,rfl⟩
  have he := LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr (LinearMap.range f).subtype_injective) y
  change (LinearMap.range f).subtype.leftInverse (f x) = y at he
  change (LinearMap.ker f).liftQ I h (f.quotKerEquivRange.symm ((LinearMap.range f).subtype.leftInverse (f x))) = _
  rw [he, f.quotKerEquivRange_symm_apply_image x y.property]
  rfl

/-- Integrate on smooth cycle classes and extend linearly to official homology. -/
def descend {n : ℕ} {X : Set (HSpace n)} {ω : AmbientForm (HSpace n) 4}
    (h : VanishesOnSmoothBoundaries X ω) : FourHomology X →ₗ[ℚ] ℂ :=
  factorExtend (V := ↥(smoothCycles X)) (W := FourHomology X) (smoothClass X) (smoothIntegral X ω)
    (ker_le (n := n) (X := X) (ω := ω) h)

theorem descend_smooth {n : ℕ} {X : Set (HSpace n)} {ω : AmbientForm (HSpace n) 4}
    (h : VanishesOnSmoothBoundaries X ω) (c : fourCycles X) (hc : IsSmoothChain c.val) :
    descend h (fourCycleClass X c) = period ω c.val := by
  let x : smoothCycles X := ⟨c,hc⟩
  have hclass : fourCycleClass X c = smoothClass X x := rfl
  rw [descend, hclass, factorExtend_apply]
  change periodLinear ω c.val = _
  exact periodLinear_apply ω c.val

/-- No smooth-representative assumption on arbitrary homology classes is needed. -/
theorem descends_iff {n : ℕ} {X : Set (HSpace n)} {ω : AmbientForm (HSpace n) 4} :
    (∃ L : FourHomology X →ₗ[ℚ] ℂ, ∀ c : fourCycles X, IsSmoothChain c.val →
      L (fourCycleClass X c) = period ω c.val) ↔ VanishesOnSmoothBoundaries X ω := by
  constructor
  · rintro ⟨L, hL⟩ b hb hs
    let c := boundaryToFourCycles X ⟨b,hb⟩
    have hz : fourCycleClass X c = fourCycleClass X 0 :=
      (fourCycleClass_eq_iff _ _).mpr ⟨b, hb, by simp only [ZeroMemClass.coe_zero, sub_zero]; rfl⟩
    change period ω c.val = _
    rw [← hL c hs, hz, map_zero, map_zero]
  · exact fun h => ⟨descend h, descend_smooth h⟩

/-- The character projection of a rational-linear complex functional for the
order-three rotation of the actual fourth homology. -/
def project (L : FourHomology cubic →ₗ[ℚ] ℂ) : FourHomology cubic →ₗ[ℚ] ℂ :=
  (1 / 3 : ℂ) • (L + cubicRoot ^ 2 • L.comp rotateFourHomology +
    cubicRoot • (L.comp rotateFourHomology).comp rotateFourHomology)

theorem project_apply (L : FourHomology cubic →ₗ[ℚ] ℂ) (x : FourHomology cubic) :
    project L x = (L x + cubicRoot ^ 2 * L (rotateFourHomology x) +
      cubicRoot * L (rotateFourHomology (rotateFourHomology x))) / 3 := by
  simp [project, div_eq_inv_mul, mul_add]

theorem project_eigen (L : FourHomology cubic →ₗ[ℚ] ℂ) (x : FourHomology cubic) :
    project L (rotateFourHomology x) = cubicRoot * project L x := by
  rw [project_apply, project_apply, rotateFourHomology_three]
  linear_combination -L (rotateFourHomology x) / 3 * primitive_cubicRoot.pow_eq_one

/-- The normalized projection fixes a value when the two successive rotations
already carry the specified character. -/
theorem project_apply_of_orbit (L : FourHomology cubic →ₗ[ℚ] ℂ) (x : FourHomology cubic)
    (h₁ : L (rotateFourHomology x) = cubicRoot * L x)
    (h₂ : L (rotateFourHomology (rotateFourHomology x)) = cubicRoot * L (rotateFourHomology x)) :
    project L x = L x := by
  rw [project_apply, h₂, h₁]
  linear_combination (2 / 3 * L x) * primitive_cubicRoot.pow_eq_one

/-- If the smooth chain periods have the prescribed character, the character
projection still agrees with every smooth period. -/
theorem project_descend_smooth {ω : AmbientForm (HSpace 5) 4}
    (h : VanishesOnSmoothBoundaries cubic ω)
    (rotation : ∀ c : fourCycles cubic, IsSmoothChain c.val →
      period ω (moveFourCycles rotateCubic c).val = cubicRoot * period ω c.val)
    (c : fourCycles cubic) (hc : IsSmoothChain c.val) :
    project (descend h) (fourCycleClass cubic c) = period ω c.val := by
  let d := moveFourCycles rotateCubic c
  have hd : IsSmoothChain d.val := isSmoothChain_move_rotate c.val hc c.property.1
  have he : IsSmoothChain (moveFourCycles rotateCubic d).val := isSmoothChain_move_rotate d.val hd d.property.1
  apply (project_apply_of_orbit _ _ ?_ ?_).trans (descend_smooth h c hc)
  · change descend h (fourCycleClass cubic d) = _
    rw [descend_smooth h d hd, descend_smooth h c hc]
    exact rotation c hc
  · change descend h (fourCycleClass cubic (moveFourCycles rotateCubic d)) = _ * descend h (fourCycleClass cubic d)
    rw [descend_smooth h _ he, descend_smooth h d hd]
    exact rotation d hd

/-- Construct a global eigenfunctional from the Stokes condition and the
character on smooth cycles; a nonzero smooth value is a nonzero homology class. -/
theorem exists_nonzero_eigenperiod {ω : AmbientForm (HSpace 5) 4}
    (h : VanishesOnSmoothBoundaries cubic ω)
    (rotation : ∀ c : fourCycles cubic, IsSmoothChain c.val →
      period ω (moveFourCycles rotateCubic c).val = cubicRoot * period ω c.val)
    (c : fourCycles cubic) (hc : IsSmoothChain c.val) (hne : period ω c.val ≠ 0) :
    ∃ L : FourHomology cubic →ₗ[ℚ] ℂ,
      (∀ z : fourCycles cubic, IsSmoothChain z.val → L (fourCycleClass cubic z) = period ω z.val) ∧
      (∀ x, L (rotateFourHomology x) = cubicRoot * L x) ∧ L (fourCycleClass cubic c) ≠ 0 :=
  ⟨project (descend h), project_descend_smooth h rotation, project_eigen _,
    by rwa [project_descend_smooth h rotation c hc]⟩

end Eigenperiod
end
end OMA.FermatFourfold
