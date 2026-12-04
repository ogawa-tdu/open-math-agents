import HodgeFermatMiddleHodge
import HodgeFermatGriffithsCharacter

/-! Values of the geometric residue in the basis of plane and Pham classes.
The rational coordinates are ordered as the coefficient of c and that of Rc. -/
namespace OMA.FermatFourfold.Pham
open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles
noncomputable section

theorem residue_in_planePhamBasis (x : FourHomology cubic) :
    mixedHomologyPeriod x =
      planePhamBasis.repr x (.inr 1) • mixedHomologyPeriod phamClass +
      planePhamBasis.repr x (.inr 0) • mixedHomologyPeriod (rotateFourHomology phamClass) := by
  have hf : mixedHomologyPeriod =
      (planePhamBasis.coord (.inr 1)).smulRight (mixedHomologyPeriod phamClass) +
      (planePhamBasis.coord (.inr 0)).smulRight (mixedHomologyPeriod (rotateFourHomology phamClass)) := by
    apply planePhamBasis.ext
    intro i
    simp only [LinearMap.add_apply,LinearMap.smulRight_apply,Module.Basis.coord_apply,Module.Basis.repr_self]
    cases i with
    | inl k =>
      simp only [planePhamBasis_apply,Sum.elim_inl,Finsupp.single_apply,Sum.inl_ne_inr,ite_false,zero_smul,add_zero]
      exact congrArg Prod.fst (orbitPeriod_yangYu k)
    | inr k =>
      fin_cases k <;> simp [planePhamBasis_apply]
  exact LinearMap.congr_fun hf x

/-- No two rational coefficient pairs give the same normalized period. -/
theorem eisenstein_value_injective : Function.Injective
    (fun p : ℚ × ℚ => ((p.1 : ℂ) + (p.2 : ℂ) * cubicRoot) * mixedHomologyPeriod phamClass) := by
  rintro ⟨a,b⟩ ⟨u,v⟩ h
  have hn := (mixed_homology_tube (1/2) (by norm_num) le_rfl).2
  have he : (a : ℂ) + (b : ℂ) * cubicRoot = (u : ℂ) + (v : ℂ) * cubicRoot :=
    mul_right_cancel₀ hn h
  have hb : b = v := by
    by_contra hne
    let q : ℚ := (u-a)/(b-v)
    have hden : (b : ℂ) - (v : ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
    have hq : (q : ℂ) = cubicRoot := by
      dsimp only [q]
      push_cast
      apply (div_eq_iff hden).mpr
      linear_combination -he
    have hp := cubicRoot_character
    rw [← hq] at hp
    have hra : q^2 + q + 1 = 0 := by exact_mod_cast hp
    nlinarith [sq_nonneg (2*q+1)]
  subst v
  have ha : a = u := by exact_mod_cast add_right_cancel he
  exact Prod.ext ha rfl

/-- Closed formula using only the coefficients of c and Rc in the
combined basis. The plane coefficients contribute zero. -/
theorem residue_coordinate_formula (x : FourHomology cubic) :
    mixedHomologyPeriod x = ((planePhamBasis.repr x (.inr 1) : ℂ) +
      (planePhamBasis.repr x (.inr 0) : ℂ) * cubicRoot) * mixedHomologyPeriod phamClass := by
  rw [residue_in_planePhamBasis x,residue_rotate_pham]
  simp only [Rat.smul_def]
  ring

/-- The image of the period is the basic nonzero Pham value times
the rational span of one and the chosen primitive cube root. -/
theorem residue_range (z : ℂ) : z ∈ LinearMap.range mixedHomologyPeriod ↔
    ∃ a b : ℚ, z = ((a : ℂ) + (b : ℂ) * cubicRoot) * mixedHomologyPeriod phamClass := by
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨_,_,residue_coordinate_formula x⟩
  · rintro ⟨a,b,rfl⟩
    refine ⟨a • phamClass + b • rotateFourHomology phamClass,?_⟩
    simp only [map_add,map_smul,residue_rotate_pham,Rat.smul_def]
    ring

end
end OMA.FermatFourfold.Pham
