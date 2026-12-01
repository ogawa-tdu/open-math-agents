import HodgeFermatJoinOrientation
import Hatcher.Singular.DoubleSimplexCycle

/-! # Comparing the chamber fold with the ordered double simplex -/

namespace OMA.FermatFourfold.AffineSkeleton

open CategoryTheory CategoryTheory.Limits Hatcher.Simplex
open OMA.HodgeFourCycles OMA.SegreChains OMA.SingularComparison
open OMA.S_wp_hodge_conjecture OMA.FermatFourfold.Pham.Join

noncomputable section

private def pinnedMap : TopCat.of (Weights 5) ⟶ TopCat.of (StandardSimplex 4) :=
  TopCat.ofHom ⟨pinnedSimplexHomeomorph 4,(pinnedSimplexHomeomorph 4).continuous⟩

private def toOrderedDouble : doubleChamber 5 ⟶ doubleSimplex 4 :=
  pushout.desc (pinnedMap ≫ doubleSimplexFirstInclusion 4) (pinnedMap ≫ doubleSimplexSecondInclusion 4) (by
    ext t
    obtain ⟨i, hi⟩ := t.property
    have hm : (pinnedSimplexHomeomorph 4 t.val) ∈ standardSimplexBoundary 4 :=
      ⟨i, by simpa [pinnedSimplexHomeomorph] using hi⟩
    exact ConcreteCategory.congr_hom (pushout.condition (f := standardSimplexBoundaryInclusion 4)
      (g := standardSimplexBoundaryInclusion 4)) ⟨pinnedSimplexHomeomorph 4 t.val,hm⟩)

private theorem push_first : toOrderedDouble.hom.comp (firstCopy 5) =
    (doubleSimplexFirstInclusion 4).hom.comp pinnedMap.hom := by
  ext t : 1
  have h : pushout.inl (boundaryInclusion 5) (boundaryInclusion 5) ≫ toOrderedDouble =
      pinnedMap ≫ doubleSimplexFirstInclusion 4 := by apply pushout.inl_desc
  exact ConcreteCategory.congr_hom h t

private theorem push_second : toOrderedDouble.hom.comp (secondCopy 5) =
    (doubleSimplexSecondInclusion 4).hom.comp pinnedMap.hom := by
  ext t : 1
  have h : pushout.inr (boundaryInclusion 5) (boundaryInclusion 5) ≫ toOrderedDouble =
      pinnedMap ≫ doubleSimplexSecondInclusion 4 := by apply pushout.inr_desc
  exact ConcreteCategory.congr_hom h t

private abbrev orderedChains :=
  (Hatcher.Reduced.augmentedSingularChainComplexFunctor coeff).obj (doubleSimplex 4)

private abbrev orderedCycle := orderedChains.liftCycles (doubleSimplexFundamentalCycle coeff 4) 4
  (by simp) (doubleSimplexFundamentalCycle_d coeff 4)

theorem differenceClass_of_nonzero (h : orderedChains.homologyπ 5 (orderedCycle 1) ≠ 0) :
    fourCycleClass _ differenceCycle ≠ 0 := by
  let K := (Hatcher.Reduced.augmentedSingularChainComplexFunctor coeff).obj (doubleSimplex 4)
  let g := K.liftCycles (doubleSimplexFundamentalCycle coeff 4) 4 (by simp)
    (doubleSimplexFundamentalCycle_d coeff 4)
  apply differenceClass_ne_zero_of_reduced toOrderedDouble.hom g
  · have hi := ConcreteCategory.congr_hom (K.liftCycles_i (doubleSimplexFundamentalCycle coeff 4) 4
      (by simp) (doubleSimplexFundamentalCycle_d coeff 4)) (1 : ℚ)
    refine hi.trans ?_
    rw [differenceChain, map_sub, pushAlong_single, pushAlong_single, push_first, push_second,
      map_sub, chainEquiv_single, chainEquiv_single]
    rfl
  · exact h

end
end OMA.FermatFourfold.AffineSkeleton
