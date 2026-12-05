import HodgeFermatPhamSimplexHomotopy
import HodgeFermatPhamLocalRaysTarget
import HodgeFermatPhamLocalEvaluationChart

/-! The regular split-root chart transports the relative class of an actual
parametrized four-simplex into the punctured projective plane. -/
namespace OMA.FermatFourfold.Pham.LocalChamber
open AlgebraicTopology CategoryTheory Hatcher.Relative OMA.SingularComparison
open OMA.S_wp_hodge_conjecture OMA.SegreGeometry OMA.SegreQuadratic
open LocalEvaluation StandardPlane
noncomputable section

private def toSlice : C(SplitRoot.Coordinates, Slice) :=
  ⟨fun z => ![z.1,z.2],by apply continuous_pi; intro i; fin_cases i <;> simp <;> fun_prop⟩

private def affinePoint : C(SplitRoot.Coordinates,projectorPlane) := affineVertex.comp toSlice

private theorem affinePoint_ne {x : SplitRoot.Coordinates} (hx : x ≠ 0) :
    affinePoint x ≠ affineVertex 0 := by
  intro h
  have h0 := (affineVertex_eq_iff 0).mpr rfl
  have e := (affineVertex_eq_iff (toSlice x)).mp ((congrArg Subtype.val h).trans h0)
  exact hx (Prod.ext (congrFun e 0) (congrFun e 1))

private abbrev puncture : Set projectorPlane := {affineVertex 0}ᶜ
private abbrev hTarget := Set.subset_univ puncture

private def toPlane : SplitRoot.targetPair ⟶ LocalChains.pair hTarget :=
  TopPair.ofHom
    (TopCat.ofHom (Y := TopCat.of (Set.univ : Set projectorPlane)) ⟨fun x : SplitRoot.Coordinates =>
      ⟨affinePoint x,Set.mem_univ _⟩,affinePoint.continuous.subtype_mk _⟩)
    (TopCat.ofHom (Y := TopCat.of puncture) ⟨fun x : {x : SplitRoot.Coordinates | x ≠ 0} =>
      ⟨affinePoint x.val,affinePoint_ne x.property⟩,
      (affinePoint.continuous.comp continuous_subtype_val).subtype_mk _⟩)
    (by ext; rfl)

variable (u : C(BarySimplex 4,SplitRoot.regularPatch))

def regularReference : Simplex 4 projectorPlane :=
  affinePoint.comp ((TopPair.Hom.fst SplitRoot.regularMap).hom.comp u)

def regularAffine : Simplex 4 projectorPlane :=
  affinePoint.comp (⟨Subtype.val,continuous_subtype_val⟩ : C(SplitRoot.regularPatch,SplitRoot.Coordinates)) |>.comp u

theorem regularReference_apply (t : BarySimplex 4) :
    regularReference u t = affineVertex ![((TopPair.Hom.fst SplitRoot.regularMap) (u t)).1,
      ((TopPair.Hom.fst SplitRoot.regularMap) (u t)).2] := rfl

theorem regularAffine_apply (t : BarySimplex 4) :
    regularAffine u t = affineVertex ![(u t).val.1,(u t).val.2] := rfl

variable (hu : ∀ x ∈ faces, (u x).val ≠ 0)

private def inputMap : LocalChains.pair (Set.subset_univ faces) ⟶ SplitRoot.regularPair :=
  TopPair.ofHom
    (TopCat.ofHom (Y := TopCat.of SplitRoot.regularPatch) ⟨fun t : (Set.univ : Set (BarySimplex 4)) =>
      u t.val,u.continuous.comp continuous_subtype_val⟩)
    (TopCat.ofHom (Y := TopCat.of {z : SplitRoot.regularPatch | z.val ≠ 0}) ⟨fun t : faces =>
      ⟨u t.val,hu t.val t.property⟩,(u.continuous.comp continuous_subtype_val).subtype_mk _⟩)
    (by ext; rfl)

include hu in
theorem regularReference_boundary : Set.MapsTo (regularReference u) faces puncture := by
  intro t ht
  apply affinePoint_ne
  let v : {x : SplitRoot.regularPatch | x.val ≠ 0} := ⟨u t,hu t ht⟩
  exact ((TopPair.Hom.snd SplitRoot.regularMap) v).property

include hu in
theorem regularAffine_boundary : Set.MapsTo (regularAffine u) faces puncture :=
  fun t ht => affinePoint_ne (hu t ht)

/-- Equality in ordinary relative singular homology of the punctured plane,
for every input simplex whose entire boundary avoids the center. -/
theorem regular_simplex_classes :
    LocalChains.ofCycle (Set.subset_univ ({affineVertex 0}ᶜ : Set projectorPlane))
      (simplexCycle (regularReference u) (regularReference_boundary u hu)) =
    LocalChains.ofCycle (Set.subset_univ ({affineVertex 0}ᶜ : Set projectorPlane))
      (simplexCycle (regularAffine u) (regularAffine_boundary u hu)) := by
  let a := inputMap u hu
  have he : simplexPairMap (regularReference u) (regularReference_boundary u hu) =
      a ≫ SplitRoot.regularMap ≫ toPlane := by ext x : 3 <;> rfl
  have hg : simplexPairMap (regularAffine u) (regularAffine_boundary u hu) =
      a ≫ SplitRoot.regularInclusion ≫ toPlane := by
    ext t : 3 <;> apply Subtype.ext <;>
      exact congrArg affinePoint (SplitRoot.regularInclusion_apply (u t.val)).symm
  rw [← universal_push (regularReference u),← universal_push (regularAffine u),he,hg]
  simp only [Functor.map_comp]
  rw [SplitRoot.regularMap_homology coeff]

end
end OMA.FermatFourfold.Pham.LocalChamber
