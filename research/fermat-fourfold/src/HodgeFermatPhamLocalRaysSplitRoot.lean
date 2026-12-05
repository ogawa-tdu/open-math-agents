import HodgeQuadraticDegree
import Hatcher.Singular.RelativeHomotopy

/-! Punctured-pair homotopy for the two local branches of the symmetric
square of the projective line, in its monic coefficient chart. -/
namespace OMA.SegreQuadratic.SplitRoot
open AlgebraicTopology CategoryTheory
noncomputable section

abbrev Coordinates := ℂ × ℂ
def chart (r s : ℂ) := {u : Coordinates | ‖u.1‖ < ‖s-r‖}

/-- The centered polynomial map on affine root coordinates. -/
def centered (r s : ℂ) (u : Coordinates) : Coordinates :=
  monicCoefficientMap (r+u.1, s+u.2) - monicCoefficientMap (r,s)

private def correction (r s : ℂ) (t : ℝ) (u : Coordinates) : Coordinates :=
  let k := (t : ℂ) * u.1 * u.2 / (s-r)
  (u.1+k, u.2-k)

private def scalarPath (c : ℂ) (t : ℝ) : ℂ := Complex.exp ((t : ℂ) * Complex.log c)

/-- Two shears and two nonzero complex dilations deform the complex
linear differential at distinct roots to the identity. -/
private def frame (r s : ℂ) (t : ℝ) (u : Coordinates) : Coordinates :=
  let x := scalarPath (-1) t * (u.1 + (t : ℂ)*u.2)
  (x, scalarPath (r-s) t * u.2 - (t : ℂ)*s*x)

private def path (r s : ℂ) (t : ℝ) (u : Coordinates) : Coordinates :=
  frame r s t (correction r s t u)

private theorem path_zero (r s : ℂ) (u : Coordinates) : path r s 0 u = u := by
  simp [path, frame, correction, scalarPath]

private theorem path_one (r s : ℂ) (hrs : r ≠ s) (u : Coordinates) :
    path r s 1 u = centered r s u := by
  have hd := sub_ne_zero.mpr hrs.symm
  apply Prod.ext <;>
    simp [path, frame, correction, scalarPath, centered, monicCoefficientMap,
      Complex.exp_log (sub_ne_zero.mpr hrs), Complex.exp_log (by norm_num : (-1 : ℂ) ≠ 0)] <;>
    field_simp <;> ring

private theorem correction_ne (r s : ℂ) (t : unitInterval) {u : Coordinates}
    (h : u ∈ chart r s) (hu : u ≠ 0) : correction r s t u ≠ 0 := by
  intro hz
  change ‖u.1‖ < ‖s-r‖ at h
  have hd : s-r ≠ 0 := norm_pos_iff.mp ((norm_nonneg _).trans_lt h)
  have h₁ := congrArg Prod.fst hz
  have h₂ := congrArg Prod.snd hz
  change u.1 + (t.val : ℂ) * u.1*u.2/(s-r) = 0 at h₁
  change u.2 - (t.val : ℂ) * u.1*u.2/(s-r) = 0 at h₂
  have hsum : u.2 = -u.1 := by linear_combination h₁ + h₂
  rw [hsum] at h₁
  have hx : u.1 * ((s-r) - (t.val : ℂ) * u.1) = 0 := by
    field_simp [hd] at h₁
    linear_combination h₁
  have hbound : ‖(t.val : ℂ) * u.1‖ < ‖s-r‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg t.property.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) t.property.2).trans_lt h
  have h₃ : u.1 = 0 := (mul_eq_zero.mp hx).resolve_right (sub_ne_zero.mpr (by
    intro he
    exact hbound.ne (congrArg norm he.symm)))
  exact hu (Prod.ext h₃ (by simp [hsum, h₃]))

private theorem path_ne (r s : ℂ) (t : unitInterval) {u : Coordinates}
    (h : u ∈ chart r s) (hu : u ≠ 0) : path r s t u ≠ 0 := by
  intro hz
  let v := correction r s t u
  have h₁ := congrArg Prod.fst hz
  have h₂ := congrArg Prod.snd hz
  change scalarPath (-1) t * (v.1 + (t.val : ℂ) * v.2) = 0 at h₁
  change scalarPath (r-s) t * v.2 - (t.val : ℂ) * s *
    (scalarPath (-1) t * (v.1 + (t.val : ℂ) * v.2)) = 0 at h₂
  rw [h₁, mul_zero, sub_zero] at h₂
  have hy := (mul_eq_zero.mp h₂).resolve_left (Complex.exp_ne_zero _)
  have hx := (mul_eq_zero.mp h₁).resolve_left (Complex.exp_ne_zero _)
  exact correction_ne r s t h hu (Prod.ext (by simpa [hy] using hx) hy)

private theorem path_continuous (r s : ℂ) :
    Continuous (fun p : ℝ × Coordinates => path r s p.1 p.2) := by
  unfold path frame correction scalarPath
  fun_prop

def sourcePair (r s : ℂ) : TopPair :=
  TopPair.ofSubset (X := TopCat.of (chart r s)) {u | u.val ≠ 0}
def targetPair : TopPair := TopPair.ofSubset (X := TopCat.of Coordinates) {u | u ≠ 0}

private def atTime (r s : ℂ) (t : unitInterval) : sourcePair r s ⟶ targetPair := by
  have h : Continuous (fun u : chart r s => path r s t u.val) :=
    (path_continuous r s).comp (continuous_const.prodMk continuous_subtype_val)
  exact TopPair.ofHom (TopCat.ofHom ⟨_,h⟩)
    (TopCat.ofHom (Y := TopCat.of {u : Coordinates | u ≠ 0})
      ⟨fun u : {u : chart r s | u.val ≠ 0} =>
        ⟨path r s t u.val.val, path_ne r s t u.val.property u.property⟩,
       (h.comp continuous_subtype_val).subtype_mk _⟩)
    (by ext; rfl)

def includeChart (r s : ℂ) : sourcePair r s ⟶ targetPair := atTime r s 0
def branchMap (r s : ℂ) : sourcePair r s ⟶ targetPair := atTime r s 1

theorem includeChart_apply (r s : ℂ) (u : chart r s) :
    (TopPair.Hom.fst (includeChart r s)) u = u.val := path_zero r s u.val
theorem branchMap_apply (r s : ℂ) (hrs : r ≠ s) (u : chart r s) :
    (TopPair.Hom.fst (branchMap r s)) u = centered r s u.val := path_one r s hrs u.val

def branchHomotopy (r s : ℂ) : TopPair.Homotopy (includeChart r s) (branchMap r s) where
  fst := {
    toFun := fun p : unitInterval × chart r s => path r s p.1 p.2.val
    continuous_toFun := (path_continuous r s).comp
      ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))
    map_zero_left := fun _ => rfl
    map_one_left := fun _ => rfl }
  snd := {
    toFun := fun p : unitInterval × {u : chart r s | u.val ≠ 0} =>
      ⟨path r s p.1 p.2.val.val, path_ne r s p.1 p.2.val.property p.2.property⟩
    continuous_toFun := ((path_continuous r s).comp
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)))).subtype_mk _
    map_zero_left := fun _ => rfl
    map_one_left := fun _ => rfl }
  w := by ext; rfl

/-- Each branch at distinct ordered roots has the same map on local fourth
homology as the inclusion of the oriented coordinate chart. -/
theorem branchMap_homology {C : Type*} [Category C] [Limits.HasCoproducts.{0} C]
    [Preadditive C] [CategoryWithHomology C] (R : C) (r s : ℂ) :
    (Hatcher.Relative.homologyFunctor R 4).map (branchMap r s) =
      (Hatcher.Relative.homologyFunctor R 4).map (includeChart r s) :=
  (Hatcher.Relative.congr_homologyMap (branchHomotopy r s) R 4).symm

end
end OMA.SegreQuadratic.SplitRoot
