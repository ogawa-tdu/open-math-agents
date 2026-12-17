import HodgeFermatIncidence
import Mathlib.LinearAlgebra.Matrix.Rank

namespace OMA.FermatFourfold

/-- The four numbers in the cubic-fourfold plane incidence rule, indexed by the
dimension of the intersection of the two affine cones. -/
def incidenceFromDimension : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | 2 => -1
  | _ + 3 => 3

private theorem rank_le_one_of_vanishing_minors (A : Matrix (Fin 3) (Fin 3) ℂ)
    (hm : ∀ r c, minorTwo A r c = 0) {p q : Fin 3} (hp : A p q ≠ 0) :
    A.rank ≤ 1 := by
  have direction : ∀ i j : Fin 3, i = j ∨ j = i + 1 ∨ i = j + 1 := by
    intro i; fin_cases i <;> decide
  have cross (r c : Fin 3) : A p q * A r c = A r q * A p c := by
    simp only [minorTwo] at hm
    rcases direction p r with h | h | h <;> rcases direction q c with g | g | g <;>
      subst_vars <;> solve | ring | linear_combination hm p q | linear_combination -hm p c
                           | linear_combination -hm r q | linear_combination hm r c
  have fac : A = Matrix.vecMulVec (fun r ↦ A r q / A p q) (A p) := by
    ext r c
    change A r c = (A r q / A p q) * A p c
    field_simp [hp]
    linear_combination cross r c
  rw [fac]
  exact Matrix.rank_vecMulVec_le _ _

private theorem two_le_rank_of_minor {A : Matrix (Fin 3) (Fin 3) ℂ} {r c : Fin 3}
    (h : minorTwo A r c ≠ 0) : 2 ≤ A.rank := by
  let rows : Fin 2 → Fin 3 := ![r, r + 1]
  let cols : Fin 2 → Fin 3 := ![c, c + 1]
  have hd : (A.submatrix rows cols).det ≠ 0 := by
    rw [Matrix.det_fin_two]
    exact h
  have hr := (A.submatrix rows cols).rank_of_det_ne_zero hd
  simpa only [hr, Fintype.card_fin] using A.rank_submatrix_le rows cols

private theorem one_le_rank_of_entry {A : Matrix (Fin 3) (Fin 3) ℂ} {r c : Fin 3}
    (h : A r c ≠ 0) : 1 ≤ A.rank := by
  let rows : Fin 1 → Fin 3 := fun _ ↦ r
  let cols : Fin 1 → Fin 3 := fun _ ↦ c
  have hd : (A.submatrix rows cols).det ≠ 0 := by
    rw [Matrix.det_unique]
    exact h
  have hr := (A.submatrix rows cols).rank_of_det_ne_zero hd
  simpa only [hr, Fintype.card_fin] using A.rank_submatrix_le rows cols

/-- For a complex three-by-three matrix the minor test reads the dimension of its kernel. -/
theorem incidenceFromMinors_eq_kernel_dimension (A : Matrix (Fin 3) (Fin 3) ℂ) :
    incidenceFromMinors A =
      incidenceFromDimension (Module.finrank ℂ (LinearMap.ker A.mulVecLin)) := by
  classical
  have sum : A.rank + Module.finrank ℂ (LinearMap.ker A.mulVecLin) = 3 := by
    simpa [Matrix.rank] using A.mulVecLin.finrank_range_add_finrank_ker
  rw [incidenceFromMinors_eq]
  split_ifs with hd hm he
  · have hr := A.rank_of_det_ne_zero hd
    simp at hr
    have : Module.finrank ℂ (LinearMap.ker A.mulVecLin) = 0 := by omega
    rw [this]; rfl
  · obtain ⟨r, c, h⟩ := hm
    have lower := two_le_rank_of_minor h
    have kn : LinearMap.ker A.mulVecLin ≠ ⊥ := by
      intro hk
      have hu := Matrix.mulVec_injective_iff_isUnit.mp (LinearMap.ker_eq_bot.mp hk)
      exact hd (A.isUnit_iff_isUnit_det.mp hu).ne_zero
    have pos := Submodule.one_le_finrank_iff.mpr kn
    have : Module.finrank ℂ (LinearMap.ker A.mulVecLin) = 1 := by omega
    rw [this]; rfl
  · push Not at hm
    obtain ⟨r, c, h⟩ := he
    have upper := rank_le_one_of_vanishing_minors A hm h
    have lower := one_le_rank_of_entry h
    have : Module.finrank ℂ (LinearMap.ker A.mulVecLin) = 2 := by omega
    rw [this]; rfl
  · push Not at he
    have hz : A = 0 := by ext r c; exact he r c
    rw [hz, Matrix.rank_zero, zero_add] at sum
    rw [hz, sum]; rfl

/-- All entries agree with the rule applied to the complex solution-space dimension. -/
theorem yangYu_kernel_dimension_incidence (ζ : ℂ) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (i j : Fin 21) :
    incidenceFromDimension (Module.finrank ℂ (LinearMap.ker (planeRestriction ζ i j).mulVecLin)) =
      planeGram i j := by
  rw [← incidenceFromMinors_eq_kernel_dimension, yangYu_complex_incidence ζ hζ]

end OMA.FermatFourfold
