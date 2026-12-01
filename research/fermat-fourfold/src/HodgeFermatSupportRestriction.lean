import HodgeCellularSingular
import Hatcher.Singular.TripleChains
import Excision.Excision

/-! Excision away from a support, followed by extension across its intersection
with the removed locus. All pairs below use the same ambient point coordinates. -/

namespace OMA.FermatFourfold.IntersectionComparison

open AlgebraicTopology CategoryTheory CategoryTheory.Limits Topology
noncomputable section

variable {E : Type} [TopologicalSpace E] {A B X Y : Set E}

def pairInclusion (hA : A ⊆ X) (hB : B ⊆ Y) (hXY : X ⊆ Y) (hAB : A ⊆ B) :
    TopPair.ofSubsets (X := TopCat.of E) hA ⟶ TopPair.ofSubsets (X := TopCat.of E) hB :=
  TopPair.ofHom (TopCat.ofHom (ContinuousMap.inclusion hXY))
    (TopCat.ofHom (ContinuousMap.inclusion hAB)) (by rfl)

omit [TopologicalSpace E] in
private theorem range_inclusion (h : A ⊆ X) : Set.range (Set.inclusion h) = Subtype.val ⁻¹' A := by
  ext x; exact ⟨fun ⟨y,hy⟩ => hy ▸ y.property, fun h => ⟨⟨x.val,h⟩,rfl⟩⟩

variable (X Q R : Set E)

private abbrev mid := X \ (Q ∩ R)
private abbrev domain := X \ R
private abbrev away := X \ Q

omit [TopologicalSpace E] in
private theorem domMid : domain X R ⊆ mid X Q R := fun _ h => ⟨h.1,fun hh => h.2 hh.2⟩
omit [TopologicalSpace E] in
private theorem awayMid : away X Q ⊆ mid X Q R := fun _ h => ⟨h.1,fun hh => h.2 hh.1⟩

/-- Excision identifies the supported pair after removing the common part of
the support and the residual locus. -/
theorem away_excision (hQ : IsClosed Q) (hR : IsClosed R) (n : ℕ) :
    IsIso ((Hatcher.Relative.homologyFunctor (ModuleCat.of ℚ ℚ) n).map
      (pairInclusion (Set.sdiff_subset : domain X R \ Q ⊆ domain X R) (awayMid X Q R)
        (domMid X Q R) (fun _ h => ⟨h.1.1,h.2⟩))) := by
  let g := pairInclusion (Set.sdiff_subset : domain X R \ Q ⊆ domain X R) (awayMid X Q R)
    (domMid X Q R) (fun _ h => ⟨h.1.1,h.2⟩)
  have hr₁ : Set.range (TopPair.Hom.fst g) = (Subtype.val : mid X Q R → E) ⁻¹' Rᶜ := by
    change Set.range (Set.inclusion (domMid X Q R)) = _
    rw [range_inclusion]
    ext x; exact ⟨fun h => h.2, fun h => ⟨x.property.1,h⟩⟩
  have hr₂ : Set.range (TopPair.ofSubsets (X := TopCat.of E) (awayMid X Q R)).map = (Subtype.val : mid X Q R → E) ⁻¹' Qᶜ := by
    change Set.range (Set.inclusion (awayMid X Q R)) = _
    rw [range_inclusion]
    ext x; exact ⟨fun h => h.2, fun h => ⟨x.property.1,h⟩⟩
  have hcl : closure (((Subtype.val : mid X Q R → E) ⁻¹' Rᶜ)ᶜ) ⊆ interior ((Subtype.val : mid X Q R → E) ⁻¹' Qᶜ) := by
    have hoQ : IsOpen ((Subtype.val : mid X Q R → E) ⁻¹' Qᶜ) := hQ.isOpen_compl.preimage continuous_subtype_val
    have hoR : IsOpen ((Subtype.val : mid X Q R → E) ⁻¹' Rᶜ) := hR.isOpen_compl.preimage continuous_subtype_val
    rw [hoQ.interior_eq,hoR.isClosed_compl.closure_eq]
    exact fun x hx hq => hx (fun hr => x.property.2 ⟨hq,hr⟩)
  have he := TopPair.homotopyEquivalences_of_excision g (IsEmbedding.inclusion (domMid X Q R)) (by
    rw [hr₁,hr₂]
    ext x
    exact ⟨fun ⟨z,hz⟩ => hz ▸ ⟨z.property.1.2,z.property.2⟩,
      fun h => ⟨⟨x.val,⟨x.property.1,h.1⟩,h.2⟩,rfl⟩⟩) (by
    rw [hr₁,hr₂]; exact hcl) (ModuleCat.of ℚ ℚ)
  obtain ⟨e,he⟩ := he
  have hi : IsIso (HomologicalComplex.homologyMap
      (SSetPair.chainComplexMap (TopPair.toSSetPair.map g) (ModuleCat.of ℚ ℚ)) n) := by
    rw [← he]
    exact (e.toHomologyIso n).isIso_hom
  exact hi

/-- If relative degree five along the omitted support vanishes, the map from
the smaller supported pair is injective in degree four. -/
theorem supported_restriction_mono (hQ : IsClosed Q) (hR : IsClosed R)
    (h₅ : IsZero ((Hatcher.Relative.homologyFunctor (ModuleCat.of ℚ ℚ) 5).obj
      (TopPair.ofSubsets (X := TopCat.of E) (Set.sdiff_subset : mid X Q R ⊆ X)))) :
    Mono ((Hatcher.Relative.homologyFunctor (ModuleCat.of ℚ ℚ) 4).map
      (pairInclusion (Set.sdiff_subset : domain X R \ Q ⊆ domain X R) Set.sdiff_subset
        Set.sdiff_subset (fun _ h => ⟨h.1.1,h.2⟩ : _ ⊆ away X Q))) := by
  let T : Hatcher.Relative.TopTriple := ⟨TopCat.of X,TopCat.of (mid X Q R),TopCat.of (away X Q),
    TopCat.ofHom (ContinuousMap.inclusion (awayMid X Q R)),
    TopCat.ofHom (ContinuousMap.inclusion Set.sdiff_subset),IsEmbedding.inclusion (awayMid X Q R),
    IsEmbedding.inclusion (Set.sdiff_subset : mid X Q R ⊆ X)⟩
  let g : TopPair.ofSubsets (X := TopCat.of E) (Set.sdiff_subset : domain X R \ Q ⊆ domain X R) ⟶
      Hatcher.Relative.TopTriple.pairAB.obj T := pairInclusion Set.sdiff_subset (awayMid X Q R)
    (domMid X Q R) (fun _ h => ⟨h.1.1,h.2⟩)
  let f := Hatcher.Relative.TopTriple.pairABToXB T
  let F := Hatcher.Relative.homologyFunctor (ModuleCat.of ℚ ℚ) 4
  haveI : IsIso (F.map g) := away_excision X Q R hQ hR 4
  haveI : Mono (F.map f) :=
    ((Hatcher.Relative.tripleSequence_exact T (ModuleCat.of ℚ ℚ) 5 4 rfl).exact 2).mono_g (h₅.eq_of_src _ _)
  exact (show Mono (F.map (g ≫ f)) by rw [F.map_comp]; infer_instance)

end
end OMA.FermatFourfold.IntersectionComparison
