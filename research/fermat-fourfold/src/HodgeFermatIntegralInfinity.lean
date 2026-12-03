import HodgeFermatFourHomology
import HodgeIntegralSingular
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic

/-! The integral relative fourth homology at infinity is cyclic.
The four strata give zero, a single copy of the integers, zero, and zero.
Exactness permits subgroups and quotients at the intermediate stages. -/
namespace OMA.FermatFourfold.Pham.Flag
open OMA.S_wp_hodge_conjecture OMA.IntegralSingular OMA.SingularComparison
open CategoryTheory CategoryTheory.Limits Hatcher.Relative AffineSkeleton
noncomputable section

private abbrev relZ {Z : Type} [TopologicalSpace Z] {A X : Set Z} (h : A ⊆ X) :=
  (homologyFunctor Zcoeff 4).obj (TopPair.ofSubsets (X := TopCat.of Z) h)

private theorem cyclic_of_left_zero {Z : Type} [TopologicalSpace Z] {B A X : Set Z}
    (i : B ⊆ A) (j : A ⊆ X) (hl : IsZero (relZ i)) [IsAddCyclic (relZ j)] :
    IsAddCyclic (relZ (i.trans j)) := by
  let T := subsetsTriple i j
  let S := tripleSequence T Zcoeff 4 3 rfl
  let f : relZ (i.trans j) ⟶ relZ j := S.map' 1 2
  have hm : Mono f := ((tripleSequence_exact T Zcoeff 4 3 rfl).exact 0).mono_g (hl.eq_of_src _ _)
  exact isAddCyclic_of_injective f.hom ((AddCommGrpCat.mono_iff_injective f).mp hm)

private theorem cyclic_of_right_zero {Z : Type} [TopologicalSpace Z] {B A X : Set Z}
    (i : B ⊆ A) (j : A ⊆ X) [IsAddCyclic (relZ i)] (hr : IsZero (relZ j)) :
    IsAddCyclic (relZ (i.trans j)) := by
  let T := subsetsTriple i j
  let S := tripleSequence T Zcoeff 4 3 rfl
  let f : relZ i ⟶ relZ (i.trans j) := S.map' 0 1
  have he : Epi f := ((tripleSequence_exact T Zcoeff 4 3 rfl).exact 0).epi_f (hr.eq_of_tgt _ _)
  exact isAddCyclic_of_surjective f.hom ((AddCommGrpCat.epi_iff_surjective f).mp he)

theorem integral_infinity_cyclic :
    IsAddCyclic ((homologyFunctor Zcoeff 4).obj Infinity.compactificationPair) := by
  have h4 : IsZero (relZ (step 4)) :=
    (PuncturedJoin.fibreFour_two_zeroWith Zcoeff).of_iso
      (relativeFlatIsoWith Zcoeff 4 1 rfl 4 ≪≫ FlagThom.flatThomWith (Fibre 4) Zcoeff 1 2)
  let e := (relativeFlatIsoWith Zcoeff 3 2 rfl 4 ≪≫ FlagThom.flatThomWith (Fibre 3) Zcoeff 2 0 ≪≫
    PuncturedJoin.fibreThree_zero_equivWith Zcoeff).addCommGroupIsoToAddEquiv
  let : IsAddCyclic (relZ (step 3)) := isAddCyclic_of_injective
    ((e.trans (AddEquiv.ulift : ULift ℤ ≃+ ℤ)).toAddMonoidHom) (e.trans AddEquiv.ulift).injective
  have h2 : IsZero (relZ (step 2)) :=
    (FlagThom.flatThomBelowWith (Fibre 2) Zcoeff 3 4 (by decide)).of_iso (relativeFlatIsoWith Zcoeff 2 3 rfl 4)
  have h1 : IsZero (relZ (step 1)) :=
    (FlagThom.flatThomBelowWith (Fibre 1) Zcoeff 4 4 (by decide)).of_iso (relativeFlatIsoWith Zcoeff 1 4 rfl 4)
  let := cyclic_of_left_zero (step 4) (step 3) h4
  let := cyclic_of_right_zero ((step 4).trans (step 3)) (step 2) h2
  have h := cyclic_of_right_zero (((step 4).trans (step 3)).trans (step 2)) (step 1) h1
  change IsAddCyclic (relZ (X := stage 1) (A := stage 5) _) at h
  have transport {A X : Set (HSpace 5)} (i : A ⊆ X) (ha : A = lastChart) (hx : X = cubic)
      (hc : IsAddCyclic (relZ i)) : IsAddCyclic (relZ Infinity.affineIncl) := by
    subst A
    subst X
    exact hc
  exact transport _ stage_five stage_one h

end
end OMA.FermatFourfold.Pham.Flag
