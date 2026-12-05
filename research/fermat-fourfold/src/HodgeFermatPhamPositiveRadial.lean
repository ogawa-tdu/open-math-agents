import HodgeFermatPhamPositiveNormal
import HodgeFermatPhamLocalRaysDegree

/-! The smooth radii on the upper star deform to its signed barycentric coordinates.
The deformation is defined on the entire normal parameter space and fixes its puncture. -/
namespace OMA.FermatFourfold.Pham
open OMA.S_wp_hodge_conjecture StandardPlane
open AlgebraicTopology CategoryTheory
noncomputable section

def packAxes (x : Fin 4 → ℝ) : Slice :=
  ![⟨x 0,x 1⟩,⟨x 2,x 3⟩]

def pairedBary (s : Finset (Fin 5)) (t : BarySimplex 4) : Slice :=
  packAxes (pairedParameters s (affine t))

private def recovered (u : Slice) : Param 4 :=
  ![|(u 1).re|, |(u 0).im|,
    1 - (|(u 0).re| + |(u 1).re| + |(u 0).im| + |(u 1).im|), |(u 1).im|]

private theorem abs_axisSign (s : Finset (Fin 5)) (i : Fin 5) :
    |(axisSign s i : ℝ)| = 1 := by
  by_cases hi : i ∈ s <;> simp [axisSign,hi]

private theorem recovered_pairedBary (s : Finset (Fin 5)) (t : BarySimplex 4) :
    recovered (pairedBary s t) = affine t := by
  have h := t.property.2
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero] at h
  change t.val 0 + (t.val 1 + (t.val 2 + (t.val 3 + t.val 4))) = 1 at h
  funext i
  fin_cases i <;>
    simp [recovered,pairedBary,packAxes,pairedParameters,bary_affine,positiveAxes,abs_axisSign,
      fun j => abs_of_nonneg (t.property.1 j),affine]
  linarith

private def deformReal (a h x : ℝ) := ((1-a) + a * h⁻¹ * |x|) * x

private theorem deformReal_zero (a : unitInterval) {h : ℝ} (hh : 0 < h) (x : ℝ) :
    deformReal a.val h x = 0 ↔ x = 0 := by
  constructor
  · intro he
    by_contra hx
    have hpos : 0 < (1-a.val) + a.val * h⁻¹ * |x| := by
      rcases a.property.1.eq_or_lt with h₀ | h₀
      · simp [← h₀]
      · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr a.property.2)
          (mul_pos (mul_pos h₀ (inv_pos.mpr hh)) (abs_pos.mpr hx))
    exact (mul_ne_zero hpos.ne' hx) he
  · rintro rfl
    simp [deformReal]

def radialDeformation (a : unitInterval) (u : Slice) (i : Fin 2) : ℂ :=
  ⟨deformReal a.val (height (recovered u)) (u i).re,
   deformReal a.val (height (recovered u)) (u i).im⟩

theorem radialDeformation_zero_iff (a : unitInterval) (u : Slice) :
    radialDeformation a u = 0 ↔ u = 0 := by
  have hh : 0 < height (recovered u) := Real.rpow_pos_of_pos (mass_pos _) _
  constructor
  · intro he
    funext i
    have e := congrFun he i
    exact Complex.ext ((deformReal_zero a hh _).mp (congrArg Complex.re e))
      ((deformReal_zero a hh _).mp (congrArg Complex.im e))
  · rintro rfl
    funext i
    apply Complex.ext <;> simp [radialDeformation,deformReal]

@[simp] theorem radialDeformation_start (u : Slice) : radialDeformation 0 u = u := by
  ext i : 1
  apply Complex.ext <;> simp [radialDeformation,deformReal]

theorem radialDeformation_end (s : Finset (Fin 5)) (t : BarySimplex 4) :
    radialDeformation 1 (pairedBary s t) = pairedRadii s t := by
  funext i
  unfold radialDeformation
  rw [recovered_pairedBary]
  fin_cases i <;> apply Complex.ext <;>
    simp [deformReal,pairedBary,packAxes,
      pairedParameters,bary_affine,positiveAxes,pairedRadii,signedRadius,
      realCoordinates,numerators,abs_axisSign,fun j => abs_of_nonneg (t.property.1 j)] <;> ring

private theorem continuous_recovered : Continuous recovered := by
  apply continuous_pi
  intro i
  fin_cases i <;> dsimp [recovered] <;> fun_prop

theorem continuous_radialDeformation :
    Continuous (fun p : unitInterval × Slice => radialDeformation p.1 p.2) := by
  have h : Continuous (fun p : unitInterval × Slice => (height (recovered p.2))⁻¹) :=
    (((height_smooth 1).continuous.comp continuous_recovered).comp continuous_snd).inv₀
      (fun _ => (Real.rpow_pos_of_pos (mass_pos _) _).ne')
  apply continuous_pi
  intro i
  dsimp [radialDeformation,deformReal]
  have mk (a b : ℝ) : Complex.mk a b = (a : ℂ) + (b : ℂ)*Complex.I := by
    apply Complex.ext <;> simp
  simp_rw [mk]
  fun_prop

/-- This includes the affine chart scale, which is a nonzero complex scalar,
as well as the ray map and the change from affine to smooth radii. -/
def chartDeformation (a : unitInterval) (u : Slice) (i : Fin 2) : ℂ :=
  Complex.exp ((a.val : ℂ) * Complex.log normalChartScale) *
    LocalRays.straight a.val (radialDeformation a u i)

private theorem chart_start (u : Slice) : chartDeformation 0 u = u := by
  funext i
  simp [chartDeformation,LocalRays.straight]

theorem chart_end (s : Finset (Fin 5)) (t : BarySimplex 4) (i : Fin 2) :
    chartDeformation 1 (pairedBary s t) i =
      normalChartScale * LocalRays.normal (pairedRadii s t i) := by
  simp [chartDeformation,Complex.exp_log normalChartScale_ne,LocalRays.straight,
    radialDeformation_end]

private theorem chart_ne_zero (a : unitInterval) {u : Slice} (hu : u ≠ 0) :
    chartDeformation a u ≠ 0 := by
  intro he
  apply hu
  apply (radialDeformation_zero_iff a u).mp
  funext i
  apply (LocalRays.straight_eq_zero_iff a _).mp
  exact (mul_eq_zero.mp (congrFun he i)).resolve_left (Complex.exp_ne_zero _)

private theorem continuous_chartDeformation :
    Continuous (fun p : unitInterval × Slice => chartDeformation p.1 p.2) := by
  apply continuous_pi
  intro i
  have hr := (continuous_apply i).comp continuous_radialDeformation
  apply Continuous.mul
  · fun_prop
  · exact LocalRays.continuous_straight.comp ((continuous_subtype_val.comp continuous_fst).prodMk hr)

def chartEndMap : slicePair ⟶ slicePair :=
  let hc : Continuous (chartDeformation 1) :=
    continuous_chartDeformation.comp (continuous_const.prodMk continuous_id)
  TopPair.ofHom (TopCat.ofHom ⟨chartDeformation 1,hc⟩)
    (TopCat.ofHom (Y := TopCat.of ({0}ᶜ : Set Slice))
      ⟨fun x : ({0}ᶜ : Set Slice) => ⟨chartDeformation 1 x.val,chart_ne_zero 1 x.property⟩,
        (hc.comp continuous_subtype_val).subtype_mk _⟩) (by rfl)

/-- A homotopy of pairs from the identity to the exact normal-coordinate map
on the signed barycentric star. -/
def chartPairHomotopy : TopPair.Homotopy (𝟙 slicePair) chartEndMap where
  fst := {
    toFun := fun p => chartDeformation p.1 p.2
    continuous_toFun := continuous_chartDeformation
    map_zero_left := chart_start
    map_one_left := fun _ => rfl }
  snd := {
    toFun := fun p : unitInterval × ({0}ᶜ : Set Slice) =>
      ⟨chartDeformation p.1 p.2.val,chart_ne_zero p.1 p.2.property⟩
    continuous_toFun := (continuous_chartDeformation.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
    map_zero_left := fun u => Subtype.ext (chart_start u.val)
    map_one_left := fun _ => rfl }
  w := by ext; rfl

theorem chartEndMap_homology {C : Type*} [Category C] [Limits.HasCoproducts.{0} C]
    [Preadditive C] [CategoryWithHomology C] (R : C) :
    (Hatcher.Relative.homologyFunctor R 4).map chartEndMap = 𝟙 _ := by
  simpa using (Hatcher.Relative.congr_homologyMap chartPairHomotopy R 4).symm

end
end OMA.FermatFourfold.Pham
