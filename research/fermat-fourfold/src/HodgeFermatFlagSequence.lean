import HodgeFermatInfinityExcision

/-! # Bounding the degree-four relative group along the flag at infinity

For four successive strata, if the first contributes zero, the second
contributes at most one dimension, and the last two contribute zero, the
relative fourth homology of the entire filtration has dimension at most one.
Only exactness at the middle term of each triple is needed.
-/
namespace OMA.FermatFourfold.Pham.Flag
open CategoryTheory CategoryTheory.Limits Hatcher.Relative OMA.SingularComparison
open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles
noncomputable section

abbrev relFour {Z : Type} [TopologicalSpace Z] {A X : Set Z} (h : A ⊆ X) :=
  (homologyFunctor coeff 4).obj (TopPair.ofSubsets (X := TopCat.of Z) h)

def AtMostOne (V : ModuleCat ℚ) := Module.Finite ℚ V ∧ Module.finrank ℚ V ≤ 1

theorem atMostOne_iso {V W : ModuleCat ℚ} (e : V ≅ W) (hw : AtMostOne W) : AtMostOne V :=
  ⟨let _ := hw.1; e.toLinearEquiv.symm.finiteDimensional,e.toLinearEquiv.finrank_eq.le.trans hw.2⟩

def subsetsTriple {Z : Type} [TopologicalSpace Z] {B A X : Set Z} (i : B ⊆ A) (j : A ⊆ X) :
    TopTriple where
  X := TopCat.of X
  A := TopCat.of A
  B := TopCat.of B
  mapBA := TopCat.ofHom (ContinuousMap.inclusion i)
  mapAX := TopCat.ofHom (ContinuousMap.inclusion j)
  isEmbedding_mapBA := Topology.IsEmbedding.inclusion i
  isEmbedding_mapAX := Topology.IsEmbedding.inclusion j

private theorem atMostOne_of_left_zero {Z : Type} [TopologicalSpace Z] {B A X : Set Z}
    (i : B ⊆ A) (j : A ⊆ X) (hl : IsZero (relFour i)) (hr : AtMostOne (relFour j)) :
    AtMostOne (relFour (i.trans j)) := by
  let T := subsetsTriple i j
  let S := tripleSequence T coeff 4 3 rfl
  let f : relFour (i.trans j) ⟶ relFour j := S.map' 1 2
  have hex := tripleSequence_exact T coeff 4 3 rfl
  have hm : Mono f := (hex.exact 0).mono_g (hl.eq_of_src _ _)
  have hi := (ModuleCat.mono_iff_injective f).mp hm
  let _ := hr.1
  exact ⟨Module.Finite.of_injective f.hom hi,(LinearMap.finrank_le_finrank_of_injective hi).trans hr.2⟩

private theorem atMostOne_of_right_zero {Z : Type} [TopologicalSpace Z] {B A X : Set Z}
    (i : B ⊆ A) (j : A ⊆ X) (hl : AtMostOne (relFour i)) (hr : IsZero (relFour j)) :
    AtMostOne (relFour (i.trans j)) := by
  let T := subsetsTriple i j
  let S := tripleSequence T coeff 4 3 rfl
  let f : relFour i ⟶ relFour (i.trans j) := S.map' 0 1
  have hex := tripleSequence_exact T coeff 4 3 rfl
  have he : Epi f := (hex.exact 0).epi_f (hr.eq_of_tgt _ _)
  have hs := (ModuleCat.epi_iff_surjective f).mp he
  let _ := hl.1
  exact ⟨Module.Finite.of_surjective f.hom hs,(LinearMap.finrank_le_finrank_of_surjective hs).trans hl.2⟩

theorem relative_four_flag_bound {Z : Type} [TopologicalSpace Z] {U A B C X : Set Z}
    (i : U ⊆ A) (j : A ⊆ B) (k : B ⊆ C) (l : C ⊆ X)
    (hA : IsZero (relFour i)) (hB : AtMostOne (relFour j))
    (hC : IsZero (relFour k)) (hX : IsZero (relFour l)) :
    AtMostOne (relFour (((i.trans j).trans k).trans l)) :=
  atMostOne_of_right_zero _ l (atMostOne_of_right_zero _ k (atMostOne_of_left_zero i j hA hB) hC) hX

end
end OMA.FermatFourfold.Pham.Flag
