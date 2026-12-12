import HodgeFermatInfinitySequence
import HodgeFermatInfinityTube
import HodgeFermatLinePurity
import Hatcher.Singular.RelativeHomotopy

/-! # Computing the deck action on relative homology in a neighbourhood of infinity -/
namespace OMA.FermatFourfold.Pham.Infinity
open OMA.S_wp_hodge_conjecture OMA.SingularComparison OMA.ProjectorCells
open CategoryTheory Hatcher.Relative Set
noncomputable section

private abbrev affineSet : Set cubic := (Subtype.val : cubic → HSpace 5) ⁻¹' lastChart

private theorem affineSet_open : IsOpen affineSet := by
  let f : cubic → ℂ := fun p => p.val (Fin.last 5,Fin.last 5)
  have eqn : affineSet = f ⁻¹' ({0}ᶜ : Set ℂ) := by
    ext p
    constructor
    · intro hp
      obtain ⟨z,hz,he,_⟩ := p.property
      have hl : z (Fin.last 5) ≠ 0 := fun h => hp.2.2 ⟨z,hz,he,h⟩
      change p.val _ ≠ 0
      rw [← he]
      exact div_ne_zero (mul_ne_zero hl (by simpa using hl)) (OMA.HolomorphicSurface.projPt_den_ne_zero hz)
    · intro hp
      refine ⟨p.property,cubic_subset_projective p.property, ?_⟩
      rintro ⟨z,hz,he,hl⟩
      apply hp
      change f p = 0
      simp only [f,← he,projPt,hl,zero_mul,zero_div]
  rw [eqn]
  exact isClosed_singleton.isOpen_compl.preimage ((continuous_apply _).comp continuous_subtype_val)

/-- A homotopy over any open neighbourhood of the divisor suffices in all
relative degrees; its restriction is allowed to take values in the full pair. -/
theorem relative_deck_of_local_homotopy
    (W : Set (HSpace 5)) (hW : W ⊆ cubic)
    (ho : IsOpen ((Subtype.val : cubic → HSpace 5) ⁻¹' W))
    (hc : ∀ p : cubic, p.val ∉ lastChart → p.val ∈ W)
    (H : (ContinuousMap.inclusion hW).Homotopy (deck.comp (ContinuousMap.inclusion hW)))
    (hA : ∀ t (p : W), p.val ∈ lastChart → (H (t,p)).val ∈ lastChart) (n : ℕ) :
    (homologyFunctor coeff n).map pairDeck = 𝟙 _ := by
  let B : Set cubic := (Subtype.val : cubic → HSpace 5) ⁻¹' W
  let cov : Hatcher.Excision.CoverCondition (X := TopCat.of cubic) affineSet B :=
    ⟨by rw [affineSet_open.interior_eq,ho.interior_eq]
        exact eq_univ_of_forall fun p => (em (p.val ∈ lastChart)).imp_right (hc p)⟩
  let j := Hatcher.Excision.coverPairHom cov ≫ (LinePurity.ambientPairIso affineIncl).inv
  let Q := homologyFunctor coeff n
  have : IsIso (Q.map j) := by
    dsimp only [j,Q]
    rw [Functor.map_comp]
    infer_instance
  let into : C(B,W) := ⟨fun p => ⟨p.val.val,p.property⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  let subInto : C(↥(affineSet ∩ B), W) := into.comp (ContinuousMap.inclusion inter_subset_right)
  let F : TopPair.Homotopy j (j ≫ pairDeck) :=
    { fst := {
        toFun := fun p => H (p.1,into p.2)
        continuous_toFun := H.continuous.comp (continuous_fst.prodMk (into.continuous.comp continuous_snd))
        map_zero_left := fun p => H.map_zero_left (into p)
        map_one_left := fun p => H.map_one_left (into p) }
      snd := {
        toFun := fun p => ⟨(H (p.1,subInto p.2)).val, hA _ _ p.2.property.1⟩
        continuous_toFun := (continuous_subtype_val.comp (H.continuous.comp
          (continuous_fst.prodMk (subInto.continuous.comp continuous_snd)))).subtype_mk _
        map_zero_left := fun p => Subtype.ext (congrArg (fun q : cubic => q.val) (H.map_zero_left (subInto p)))
        map_one_left := fun p => Subtype.ext (congrArg (fun q : cubic => q.val) (H.map_one_left (subInto p))) }
      w := by ext x : 1; rfl }
  have he := Hatcher.Relative.congr_homologyMap F coeff n
  change Q.map j = Q.map (j ≫ pairDeck) at he
  exact (cancel_epi (Q.map j)).mp
    ((Q.map_comp j pairDeck).symm.trans (he.symm.trans (Category.comp_id (Q.map j)).symm))

/-- Rotation fixes every relative homology group of the compactification pair. -/
theorem relative_deck_identity (n : ℕ) : (homologyFunctor coeff n).map pairDeck = 𝟙 _ :=
  relative_deck_of_local_homotopy Tube.neighborhood Tube.subset_cubic Tube.open_in_cubic
    (fun p => Tube.contains_infinity p.property) Tube.homotopy Tube.stays_affine n

theorem relative_deck_fixed (n : ℕ) (z : (homologyFunctor coeff n).obj compactificationPair) :
    ((homologyFunctor coeff n).map pairDeck) z = z :=
  ConcreteCategory.congr_hom (relative_deck_identity n) z

end
end OMA.FermatFourfold.Pham.Infinity
