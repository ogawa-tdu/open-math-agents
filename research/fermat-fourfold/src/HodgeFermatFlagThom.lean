import HodgeFermatFlagThomShift

/-! # Excision on the positive side of a trivial real normal direction -/

namespace OMA.FermatFourfold.FlagThom

open CategoryTheory CategoryTheory.Limits Hatcher.Relative OMA.SingularComparison
open scoped ContinuousMap

noncomputable section

variable {Y : Type} [TopologicalSpace Y] (A : Set Y)

private abbrev Pos := Set.Ioi (0 : ℝ)
private abbrev U := {p : realOff A | 0 < p.val.2}
private abbrev D := (Prod.fst : Y × Pos → Y) ⁻¹' A

private def positiveHomeo : U A ≃ₜ (Y × Pos) where
  toFun p := (p.val.val.1,⟨p.val.val.2,p.property⟩)
  invFun p := ⟨⟨(p.1,p.2.val),Or.inr p.2.property.ne'⟩,p.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).prodMk
    ((continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _)
  continuous_invFun := ((continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).subtype_mk _).subtype_mk _

universe u v
variable {C : Type u} [Category.{v} C] [Abelian C] [CategoryTheory.Limits.HasCoproducts.{0} C]

private def excision (M : C) (ha : IsOpen A) (n : ℕ) :
    (homologyFunctor M n).obj (TopPair.ofSubsets (X := TopCat.of (Y × ℝ)) (lower_le A)) ≅
    (homologyFunctor M n).obj (TopPair.ofSubset (X := TopCat.of (Y × Pos)) (D A)) := by
  let B := (Subtype.val : realOff A → Y × ℝ) ⁻¹' lower A
  have ho : IsOpen B := (lower_open A ha).preimage continuous_subtype_val
  have hu : IsOpen (U A) := isOpen_lt continuous_const (continuous_snd.comp continuous_subtype_val)
  have hsub : Bᶜ ⊆ U A := by
    intro p hp
    have hB : ¬(p.val.1 ∈ A ∨ p.val.2 < 0) := hp
    exact lt_of_le_of_ne (le_of_not_gt (fun h => hB (Or.inr h)))
      ((p.property.resolve_left (fun h => hB (Or.inl h))).symm)
  let e := (positiveHomeo A).trans (Homeomorph.Set.univ _).symm
  have he (p : U A) : p.val ∈ B ↔ (e p).val ∈ D A := by
    change (p.val.val.1 ∈ A ∨ p.val.val.2 < 0) ↔ p.val.val.1 ∈ A
    exact or_iff_left (not_lt.mpr p.property.le)
  exact (homologyFunctor M n).mapIso (LinePurity.ambientPairIso (lower_le A)) ≪≫
    LinePurity.chartHomologyIsoWith M ho hu hsub (ha.preimage continuous_fst) isOpen_univ
      (Set.subset_univ _) e he n

private def forgetPositive (Z : Type) [TopologicalSpace Z] : (Z × Pos) ≃ₕ Z := by
  letI : ContractibleSpace Pos := (convex_Ioi (0 : ℝ)).contractibleSpace ⟨1,by simp⟩
  exact ((ContinuousMap.HomotopyEquiv.refl Z).prodCongr (ContractibleSpace.hequiv Pos Unit).some).trans
    (Homeomorph.prodUnique Z Unit).toHomotopyEquiv

private def positiveSubspace : D A ≃ₜ (A × Pos) where
  toFun p := (⟨p.val.1,p.property⟩,p.val.2)
  invFun p := ⟨(p.1.val,p.2),p.1.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
    (continuous_snd.comp continuous_subtype_val)
  continuous_invFun := ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).subtype_mk _

private def projectionIso (M : C) (n : ℕ) : (homologyFunctor M n).obj (TopPair.ofSubset (X := TopCat.of (Y × Pos)) (D A)) ≅
    (homologyFunctor M n).obj (TopPair.ofSubset (X := TopCat.of Y) A) := by
  let f : TopPair.ofSubset (X := TopCat.of (Y × Pos)) (D A) ⟶ TopPair.ofSubset (X := TopCat.of Y) A :=
    TopPair.ofHom (TopCat.ofHom (forgetPositive Y).toFun)
      (TopCat.ofHom ((positiveSubspace A).toHomotopyEquiv.trans (forgetPositive A)).toFun) (by ext; rfl)
  have hf : IsIso ((homologyFunctor M n).map f) := by
    apply homologyMap_isIso_of_components
    · exact fun j => (Hatcher.Singular.homologyIsoOfHomotopyEquiv
        ((positiveSubspace A).toHomotopyEquiv.trans (forgetPositive A)) M j).isIso_hom
    · exact fun j => (Hatcher.Singular.homologyIsoOfHomotopyEquiv (forgetPositive Y) M j).isIso_hom
  exact @asIso _ _ _ _ _ hf

/-- Adding one trivial real direction shifts relative homology by one. -/
def realShiftWith (M : C) (ha : IsOpen A) (n : ℕ) :
    (homologyFunctor M (n+1)).obj (TopPair.ofSubset (X := TopCat.of (Y × ℝ)) (realOff A)) ≅
    (homologyFunctor M n).obj (TopPair.ofSubset (X := TopCat.of Y) A) :=
  realConnectingIsoWith A M n ≪≫ excision A M ha n ≪≫ projectionIso A M n

abbrev realShift (ha : IsOpen A) (n : ℕ) := realShiftWith A coeff ha n

end
end OMA.FermatFourfold.FlagThom
