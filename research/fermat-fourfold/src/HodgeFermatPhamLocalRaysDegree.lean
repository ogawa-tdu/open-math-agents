import HodgeFermatPhamLocalRays
import HodgeFermatStandardPlaneGeometry
import Hatcher.Singular.RelativeHomotopy

/-! The signed local normal map on the two coordinate pairs of Yang–Yu
plane zero induces the identity on relative fourth homology. -/
namespace OMA.FermatFourfold.Pham.LocalRays
open OMA.FermatFourfold.StandardPlane AlgebraicTopology CategoryTheory
noncomputable section

/-- In paired coordinate order the two real components of each complex
parameter index the two oriented copies of the broken ray. -/
def pairedCones (u : Slice) : Fin 4 → ℂ :=
  ![cone (u 0).re, cone (u 0).im, cone (u 1).re, cone (u 1).im]

/-- The two graph equations on the free coordinate pairs of plane zero. -/
def pairedEquations (w : Fin 4 → ℂ) : Slice :=
  ![w 1 + cubicRoot^2*w 0, w 3 + cubicRoot^2*w 2]

theorem pairedEquations_on_cones (u : Slice) :
    pairedEquations (pairedCones u) = fun i => normal (u i) := by
  funext i
  fin_cases i <;> simp [pairedEquations, pairedCones, normal, eta_eq_phase]

private def productStraight (a : unitInterval) (u : Slice) : Slice :=
  fun i => straight a.val (u i)

private theorem continuous_productStraight :
    Continuous (fun p : unitInterval × Slice => productStraight p.1 p.2) := by
  apply continuous_pi
  intro i
  exact continuous_straight.comp ((continuous_subtype_val.comp continuous_fst).prodMk
    ((continuous_apply i).comp continuous_snd))

private theorem productStraight_ne (a : unitInterval) {u : Slice} (hu : u ≠ 0) :
    productStraight a u ≠ 0 := by
  intro hz
  apply hu
  funext i
  exact (straight_eq_zero_iff a (u i)).mp (congrFun hz i)

@[simp] private theorem productStraight_zero (u : Slice) : productStraight 0 u = u := by
  ext i : 1
  simp [productStraight, straight]

@[simp] private theorem productStraight_one (u : Slice) :
    productStraight 1 u = pairedEquations (pairedCones u) := by
  rw [pairedEquations_on_cones]
  funext i
  simp [productStraight, straight]

/-- Endomorphism of the punctured normal pair from the two actual graph equations. -/
def productNormalPairMap : slicePair ⟶ slicePair := by
  have h : Continuous (productStraight 1) :=
    continuous_productStraight.comp (continuous_const.prodMk continuous_id)
  exact TopPair.ofHom (TopCat.ofHom ⟨productStraight 1, h⟩)
    (TopCat.ofHom (Y := TopCat.of ({0}ᶜ : Set Slice))
      ⟨fun u : ({0}ᶜ : Set Slice) => ⟨productStraight 1 u.val, productStraight_ne 1 u.property⟩,
        (h.comp continuous_subtype_val).subtype_mk _⟩)
    (by ext; rfl)

theorem productNormalPairMap_apply (u : Slice) :
    (TopPair.Hom.fst productNormalPairMap) u = pairedEquations (pairedCones u) := productStraight_one u

/-- The homotopy preserves the puncture for its entire duration. -/
def productNormalPairHomotopy : TopPair.Homotopy (𝟙 slicePair) productNormalPairMap where
  fst := {
    toFun := fun p => productStraight p.1 p.2
    continuous_toFun := continuous_productStraight
    map_zero_left := productStraight_zero
    map_one_left := fun _ => rfl }
  snd := {
    toFun := fun p : unitInterval × ({0}ᶜ : Set Slice) =>
      ⟨productStraight p.1 p.2.val, productStraight_ne p.1 p.2.property⟩
    continuous_toFun := (continuous_productStraight.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd))).subtype_mk _
    map_zero_left := fun u => Subtype.ext (productStraight_zero u.val)
    map_one_left := fun _ => rfl }
  w := by ext; rfl

/-- The product of the two positive local crossings fixes every fourth relative
homology class, for any coefficient object, including ℤ and ℚ. -/
theorem productNormalPairMap_homology {C : Type*} [Category C] [Limits.HasCoproducts.{0} C]
    [Preadditive C] [CategoryWithHomology C] (R : C) :
    (Hatcher.Relative.homologyFunctor R 4).map productNormalPairMap = 𝟙 _ := by
  simpa using (Hatcher.Relative.congr_homologyMap productNormalPairHomotopy R 4).symm

end
end OMA.FermatFourfold.Pham.LocalRays
