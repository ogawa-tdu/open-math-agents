import HodgeFermatPhamPositiveOrientation
import Hatcher.Singular.RelativeHomotopy

/-! The even reordering of the chamber's vertices is isotopic to the identity
on the punctured four-dimensional parameter space. -/
namespace OMA.FermatFourfold.Pham.LocalChamber
open AlgebraicTopology CategoryTheory Hatcher.Relative OMA.S_wp_hodge_conjecture
noncomputable section

private abbrev R4 := Fin 4 → ℝ

/-- In centered barycentrics the omitted coordinate moves from zero to three.
The induced permutation of the five coordinates is a three-cycle. -/
def cyclic (x : R4) : R4 := ![-(x 0 + x 1 + x 2 + x 3),x 1,x 0,x 3]

theorem cyclic_cube (x : R4) : cyclic (cyclic (cyclic x)) = x := by
  funext i
  fin_cases i <;> simp [cyclic] <;> ring

private theorem cyclic_zero : cyclic 0 = 0 := by
  funext i
  fin_cases i <;> simp [cyclic]

private theorem cyclic_add (x y : R4) : cyclic (x + y) = cyclic x + cyclic y := by
  funext i
  fin_cases i <;> simp [cyclic]
  ring

private theorem cyclic_smul (r : ℝ) (x : R4) : cyclic (r • x) = r • cyclic x := by
  funext i
  fin_cases i <;> simp [cyclic,smul_eq_mul]
  ring

private theorem continuous_cyclic : Continuous cyclic := by
  apply continuous_pi
  intro i
  fin_cases i <;> unfold cyclic <;> simp <;> fun_prop

def turn (t : unitInterval) (x : R4) := (1-t.val) • x + t.val • cyclic x

private theorem continuous_turn : Continuous (fun p : unitInterval × R4 => turn p.1 p.2) :=
  ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul continuous_snd).add
    ((continuous_subtype_val.comp continuous_fst).smul (continuous_cyclic.comp continuous_snd))

/-- Straight interpolation is nonsingular: for `a=1−t` its inverse up to
a positive scalar is `a² I − at A + t² A²`, since `A³=I`. -/
theorem turn_ne_zero (t : unitInterval) {x : R4} (hx : x ≠ 0) : turn t x ≠ 0 := by
  intro he
  apply hx
  change (1-t.val) • x + t.val • cyclic x = 0 at he
  have he₂ := congrArg cyclic he
  simp only [cyclic_add,cyclic_smul,cyclic_zero] at he₂
  have he₃ := congrArg cyclic he₂
  simp only [cyclic_add,cyclic_smul,cyclic_zero,cyclic_cube] at he₃
  have coeff : 0 < (1-t.val)^3 + t.val^3 := by
    nlinarith [sq_nonneg (t.val-(1/2 : ℝ))]
  funext i
  have a := congrFun he i
  have b := congrFun he₂ i
  have c := congrFun he₃ i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at a b c ⊢
  apply (mul_eq_zero.mp (show ((1-t.val)^3 + t.val^3) * x i = 0 by
    linear_combination (1-t.val)^2*a - t.val*(1-t.val)*b + t.val^2*c)).resolve_left coeff.ne'

private abbrev puncturedPair := TopPair.ofSubsets (X := TopCat.of R4) (Set.subset_univ ({0}ᶜ : Set R4))

def cyclicMap : puncturedPair ⟶ puncturedPair :=
  TopPair.ofHom
    (TopCat.ofHom (Y := TopCat.of (Set.univ : Set R4))
      ⟨fun x : (Set.univ : Set R4) => ⟨cyclic x.val,Set.mem_univ _⟩,
       (continuous_cyclic.comp continuous_subtype_val).subtype_mk _⟩)
    (TopCat.ofHom (Y := TopCat.of ({0}ᶜ : Set R4))
      ⟨fun x : ({0}ᶜ : Set R4) => ⟨cyclic x.val, fun h => x.property (by
        have e := congrArg (fun y => cyclic (cyclic y)) (show cyclic x.val = 0 from h)
        change x.val = 0
        simpa only [cyclic_cube,cyclic_zero] using e)⟩,
       (continuous_cyclic.comp continuous_subtype_val).subtype_mk _⟩)
    (by ext; rfl)

def cyclicHomotopy : TopPair.Homotopy (𝟙 puncturedPair) cyclicMap where
  fst := {
    toFun := fun p : unitInterval × (Set.univ : Set R4) => ⟨turn p.1 p.2.val,Set.mem_univ _⟩
    continuous_toFun := (continuous_turn.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd))).subtype_mk _
    map_zero_left := fun x => Subtype.ext (by change turn 0 x.val = x.val; simp [turn])
    map_one_left := fun x => Subtype.ext (by change turn 1 x.val = cyclic x.val; simp [turn]) }
  snd := {
    toFun := fun p : unitInterval × ({0}ᶜ : Set R4) =>
      ⟨turn p.1 p.2.val,turn_ne_zero p.1 p.2.property⟩
    continuous_toFun := (continuous_turn.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd))).subtype_mk _
    map_zero_left := fun x => Subtype.ext (by change turn 0 x.val = x.val; simp [turn])
    map_one_left := fun x => Subtype.ext (by change turn 1 x.val = cyclic x.val; simp [turn]) }
  w := by ext; rfl

theorem cyclic_homology {C : Type*} [Category C] [Limits.HasCoproducts.{0} C]
    [Preadditive C] [CategoryWithHomology C] (R : C) (n : ℕ) :
    (homologyFunctor R n).map cyclicMap = 𝟙 _ := by
  simpa using (congr_homologyMap cyclicHomotopy R n).symm

def centeredSimplex : Simplex 4 R4 :=
  ⟨fun t i => t.val i.succ - 1/5,continuous_pi fun i =>
    ((continuous_apply i.succ).comp continuous_subtype_val).sub continuous_const⟩

theorem centered_paired (t : BarySimplex 4) :
    cyclic (centeredSimplex t) = pairedParameters ∅ (affine t) - fun _ => 1/5 := by
  have h := t.property.2
  simp [Fin.sum_univ_succ] at h
  funext i
  fin_cases i <;>
    simp [cyclic,centeredSimplex,pairedParameters,bary_affine,axisSign,positiveAxes]
  linarith

end
end OMA.FermatFourfold.Pham.LocalChamber
