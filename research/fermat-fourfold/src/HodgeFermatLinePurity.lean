import HodgeCellularSingular
import Hatcher.Singular.ContractibleAmbientRelative
import Hatcher.Excision.BinaryCover
import Hatcher.Sphere.Homology
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! # Relative homology along a flat complex subspace

A contractible longitudinal factor can be removed. Radial projection of the
punctured normal factor then identifies its reduced homology with that of a
sphere. Excision permits arbitrary open neighborhoods of the zero section.
-/

namespace OMA.FermatFourfold.LinePurity

open CategoryTheory CategoryTheory.Limits AlgebraicTopology Set Metric
open scoped ContinuousMap
noncomputable section

private def forgetFactor (A B : Type) [TopologicalSpace A] [TopologicalSpace B]
    [ContractibleSpace B] : (A × B) ≃ₕ A :=
  ((ContinuousMap.HomotopyEquiv.refl A).prodCongr (ContractibleSpace.hequiv B Unit).some).trans
    (Homeomorph.prodUnique A Unit).toHomotopyEquiv

/-- Deleting zero from a complex vector space leaves a space of the homotopy
type of the sphere of dimension one less than its real dimension. -/
def puncturedSphere (k d : ℕ) (hd : 2*k = d+1) :
    ({0}ᶜ : Set (Fin k → ℂ)) ≃ₕ TopCat.sphere.{0} d := by
  let E := EuclideanSpace ℝ (Fin (d+1))
  let B := Module.finBasisOfFinrankEq ℝ (Fin k → ℂ) (n := d+1)
    (by simpa [Module.finrank_pi_fintype, Complex.finrank_real_complex, Nat.mul_comm] using hd)
  let e : (Fin k → ℂ) ≃L[ℝ] E :=
    B.equivFun.toContinuousLinearEquiv.trans (EuclideanSpace.equiv _ ℝ).symm
  let p : ({0}ᶜ : Set (Fin k → ℂ)) ≃ₜ ({0}ᶜ : Set E) :=
    e.toHomeomorph.subtype fun x => by change x ≠ 0 ↔ e x ≠ 0; rw [map_ne_zero_iff e e.injective]
  let : ContractibleSpace (Ioi (0 : ℝ)) := (convex_Ioi (0 : ℝ)).contractibleSpace ⟨1, by simp⟩
  exact p.toHomotopyEquiv.trans ((homeomorphUnitSphereProd E).toHomotopyEquiv.trans
    ((forgetFactor (sphere (0 : E) 1) (Ioi (0 : ℝ))).trans
      (Hatcher.Sphere.sphereULiftHomeomorph d).symm.toHomotopyEquiv))

variable (B : Type) [TopologicalSpace B] (k : ℕ)

/-- The complement of the zero section of the trivial normal bundle. -/
def offSection : Set (B × (Fin k → ℂ)) := {p | p.2 ≠ 0}

def flatPair : TopPair := TopPair.ofSubset (X := TopCat.of (B × (Fin k → ℂ))) (offSection B k)

private def offSectionHomeomorph :
    offSection B k ≃ₜ ({0}ᶜ : Set (Fin k → ℂ)) × B where
  toFun p := (⟨p.1.2,p.2⟩,p.1.1)
  invFun z := ⟨(z.2,z.1.1),z.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := ((continuous_snd.comp continuous_subtype_val).subtype_mk _).prodMk
    (continuous_fst.comp continuous_subtype_val)
  continuous_invFun := (continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst)).subtype_mk _

variable [ContractibleSpace B]

universe u v
variable {C : Type u} [Category.{v} C] [Abelian C] [CategoryTheory.Limits.HasCoproducts.{0} C]

private def excise (M : C) {Y : TopCat.{0}} {A W : Set Y} (h : Hatcher.Excision.CoverCondition A W)
    (n : ℕ) := @asIso _ _ _ _
      ((Hatcher.Relative.homologyFunctor M n).map (Hatcher.Excision.coverPairHom h))
      (Hatcher.Excision.coverHomologyMap_isIso h M n)

/-- A positive-degree relative group in the flat model is the reduced homology
of the linking sphere, in degree one lower. -/
def flatHomologyIsoWith (M : C) (d j : ℕ) (hd : 2*k = d+1) :
    (Hatcher.Relative.homologyFunctor M (j+1)).obj (flatPair B k) ≅
    (Hatcher.Reduced.homologyFunctor M j).obj (TopCat.sphere.{0} d) := by
  let R := M
  let : ContractibleSpace (flatPair B k).fst := inferInstanceAs (ContractibleSpace (B × (Fin k → ℂ)))
  exact Hatcher.Relative.contractibleAmbientRelativeHomologyIso (flatPair B k) R (j+1) j rfl ≪≫
    Hatcher.Reduced.homologyIsoOfHomotopyEquiv
      ((offSectionHomeomorph B k).toHomotopyEquiv.trans
        ((forgetFactor _ B).trans (puncturedSphere k d hd))) R j

def flatHomologyIso (d j : ℕ) (hd : 2*k = d+1) :
    (Hatcher.Relative.homologyFunctor (ModuleCat.of ℚ ℚ) (j+1)).obj (flatPair B k) ≅
    (Hatcher.Reduced.homologyFunctor (ModuleCat.of ℚ ℚ) j).obj (TopCat.sphere.{0} d) :=
  flatHomologyIsoWith B k (ModuleCat.of ℚ ℚ) d j hd

theorem flatHomology_isZeroWith (M : C) (d j : ℕ) (hd : 2*k = d+1) (hj : j ≠ d) :
    IsZero ((Hatcher.Relative.homologyFunctor M (j+1)).obj (flatPair B k)) :=
  ((Hatcher.Sphere.reducedHomology_sphere.{0} M d).2 j hj).of_iso
    (flatHomologyIsoWith B k M d j hd)

theorem flatHomology_isZero (d j : ℕ) (hd : 2*k = d+1) (hj : j ≠ d) :
    IsZero ((Hatcher.Relative.homologyFunctor (ModuleCat.of ℚ ℚ) (j+1)).obj (flatPair B k)) :=
  flatHomology_isZeroWith B k (ModuleCat.of ℚ ℚ) d j hd hj

omit [ContractibleSpace B] in
private theorem cover {W : Set (B × (Fin k → ℂ))} (hW : IsOpen W)
    (hzero : ∀ b : B, (b,0) ∈ W) : Hatcher.Excision.CoverCondition
      (X := TopCat.of (B × (Fin k → ℂ))) (offSection B k) W where
  union_interior := by
    have ho : IsOpen (offSection B k) :=
      isClosed_singleton.isOpen_compl.preimage continuous_snd
    rw [ho.interior_eq, hW.interior_eq]
    apply eq_univ_of_forall
    rintro ⟨b,v⟩
    by_cases hv : v = 0
    · exact Or.inr (hv ▸ hzero b)
    · exact Or.inl hv

/-- Excision is valid on any open neighborhood of the entire zero section. -/
theorem flatNeighborhood_isZero {W : Set (B × (Fin k → ℂ))} (hW : IsOpen W)
    (hzero : ∀ b : B, (b,0) ∈ W) (d j : ℕ) (hd : 2*k = d+1) (hj : j ≠ d) :
    IsZero ((Hatcher.Relative.homologyFunctor (ModuleCat.of ℚ ℚ) (j+1)).obj
      (TopPair.of (TopCat.ofHom (ContinuousMap.inclusion
        (Set.inter_subset_right : offSection B k ∩ W ⊆ W)))
        (Topology.IsEmbedding.inclusion (Set.inter_subset_right : offSection B k ∩ W ⊆ W)))) := by
  exact (flatHomology_isZero B k d j hd hj).of_iso
    (excise (ModuleCat.of ℚ ℚ) (cover B k hW hzero) (j+1))

/-- A complex line in a complex fourfold has flat normal complex dimension
three, so the two obstruction groups in the triple sequence vanish. -/
theorem flatLine_vanishing :
    IsZero ((Hatcher.Relative.homologyFunctor (ModuleCat.of ℚ ℚ) 4).obj (flatPair ℂ 3)) ∧
    IsZero ((Hatcher.Relative.homologyFunctor (ModuleCat.of ℚ ℚ) 5).obj (flatPair ℂ 3)) :=
  ⟨flatHomology_isZero ℂ 3 5 3 rfl (by decide), flatHomology_isZero ℂ 3 5 4 rfl (by decide)⟩

/-- The same vanishing calculation for a point in a coordinate neighborhood. -/
theorem punctured_isZeroWith (M : C) (k d j : ℕ) (hd : 2*k = d+1) (hj : j ≠ d) :
    IsZero ((Hatcher.Relative.homologyFunctor M (j+1)).obj
      (TopPair.ofSubset (X := TopCat.of (Fin k → ℂ)) ({0}ᶜ : Set (Fin k → ℂ)))) := by
  let P := TopPair.ofSubset (X := TopCat.of (Fin k → ℂ)) ({0}ᶜ : Set (Fin k → ℂ))
  let R := M
  let : ContractibleSpace P.fst := inferInstanceAs (ContractibleSpace (Fin k → ℂ))
  exact ((Hatcher.Sphere.reducedHomology_sphere.{0} R d).2 j hj).of_iso
    (Hatcher.Relative.contractibleAmbientRelativeHomologyIso P R (j+1) j rfl ≪≫
      Hatcher.Reduced.homologyIsoOfHomotopyEquiv (puncturedSphere k d hd) R j)

theorem punctured_isZero (k d j : ℕ) (hd : 2*k = d+1) (hj : j ≠ d) :
    IsZero ((Hatcher.Relative.homologyFunctor (ModuleCat.of ℚ ℚ) (j+1)).obj
      (TopPair.ofSubset (X := TopCat.of (Fin k → ℂ)) ({0}ᶜ : Set (Fin k → ℂ)))) :=
  punctured_isZeroWith (ModuleCat.of ℚ ℚ) k d j hd hj

section Charts

variable {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]

private def nested (A W : Set Y) : (A ∩ W : Set Y) ≃ₜ {w : W | w.val ∈ A} where
  toFun w := ⟨⟨w.val,w.property.2⟩,w.property.1⟩
  invFun w := ⟨w.val.val,w.property,w.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

/-- Transport a pair of relative neighborhoods across a chart which identifies
the two deleted subsets. -/
private def chartPairIso {A W : Set Y} {D V : Set Z} (e : W ≃ₜ V)
    (he : ∀ w : W, w.val ∈ A ↔ (e w).val ∈ D) :
    TopPair.ofSubsets (X := TopCat.of Y) (Set.inter_subset_right : A ∩ W ⊆ W) ≅
    TopPair.ofSubsets (X := TopCat.of Z) (Set.inter_subset_right : D ∩ V ⊆ V) :=
  MorphismProperty.Arrow.isoMk
    (TopCat.isoOfHomeo ((nested A W).trans ((e.subtype he).trans (nested D V).symm)))
    (TopCat.isoOfHomeo e) (by ext; rfl)

private theorem chartCover {A W : Set Y} (hA : IsOpen A) (hW : IsOpen W) (hc : Aᶜ ⊆ W) :
    Hatcher.Excision.CoverCondition (X := TopCat.of Y) A W where
  union_interior := by
    rw [hA.interior_eq,hW.interior_eq]
    exact eq_univ_of_forall fun y => (em (y ∈ A)).imp_right (fun h => hc h)

/-- Excision in the two ambient spaces and the chart identify their
relative homology groups, in every degree. -/
def chartHomologyIsoWith (M : C) {A W : Set Y} {D V : Set Z}
    (hA : IsOpen A) (hW : IsOpen W) (hc : Aᶜ ⊆ W)
    (hD : IsOpen D) (hV : IsOpen V) (ht : Dᶜ ⊆ V)
    (e : W ≃ₜ V) (he : ∀ w : W, w.val ∈ A ↔ (e w).val ∈ D) (n : ℕ) :
    (Hatcher.Relative.homologyFunctor M n).obj
        (TopPair.ofSubset (X := TopCat.of Y) A) ≅
      (Hatcher.Relative.homologyFunctor M n).obj
        (TopPair.ofSubset (X := TopCat.of Z) D) :=
  (excise M (chartCover hA hW hc) n).symm ≪≫
  (Hatcher.Relative.homologyFunctor M n).mapIso (chartPairIso e he) ≪≫
  excise M (chartCover hD hV ht) n

def chartHomologyIso {A W : Set Y} {D V : Set Z}
    (hA : IsOpen A) (hW : IsOpen W) (hc : Aᶜ ⊆ W)
    (hD : IsOpen D) (hV : IsOpen V) (ht : Dᶜ ⊆ V)
    (e : W ≃ₜ V) (he : ∀ w : W, w.val ∈ A ↔ (e w).val ∈ D) (n : ℕ) :
    (Hatcher.Relative.homologyFunctor (ModuleCat.of ℚ ℚ) n).obj
        (TopPair.ofSubset (X := TopCat.of Y) A) ≅
      (Hatcher.Relative.homologyFunctor (ModuleCat.of ℚ ℚ) n).obj
        (TopPair.ofSubset (X := TopCat.of Z) D) :=
  chartHomologyIsoWith (ModuleCat.of ℚ ℚ) hA hW hc hD hV ht e he n

/-- Reinterpret an inclusion of subsets as the subset in the larger carrier. -/
def ambientPairIso {A X : Set Y} (h : A ⊆ X) :
    TopPair.ofSubsets (X := TopCat.of Y) h ≅
      TopPair.ofSubset (X := TopCat.of X) ((Subtype.val : X → Y) ⁻¹' A) := by
  let e : A ≃ₜ ((Subtype.val : X → Y) ⁻¹' A) :=
    { toFun := fun a => ⟨⟨a.val,h a.property⟩,a.property⟩
      invFun := fun a => ⟨a.val.val,a.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  exact MorphismProperty.Arrow.isoMk (TopCat.isoOfHomeo e) (Iso.refl _) (by ext; rfl)

end Charts

end
end OMA.FermatFourfold.LinePurity
