import HodgeFermatJoinPinch
import Hatcher.Singular.Reduced

/-! # Comparing the explicit chamber cycle with reduced singular homology -/

namespace OMA.FermatFourfold.AffineSkeleton

open CategoryTheory OMA.HodgeFourCycles OMA.SegreChains OMA.SingularComparison
open OMA.S_wp_hodge_conjecture

noncomputable section

private abbrev augmented (Y : TopCat.{0}) :=
  (Hatcher.Reduced.augmentedSingularChainComplexFunctor coeff).obj Y

/-- A bounding five-chain would kill the image of the ordered difference in
the augmented singular homology of every continuous image of the double simplex. -/
theorem differenceClass_ne_zero_of_reduced {Y : TopCat.{0}} (f : C(doubleChamber 5,Y))
    (g : coeff ⟶ (augmented Y).cycles 5)
    (hg : (augmented Y).iCycles 5 (g 1) = chainEquiv Y 4 (pushAlong f 4 differenceChain))
    (hn : (augmented Y).homologyπ 5 (g 1) ≠ 0) : fourCycleClass _ differenceCycle ≠ 0 := by
  intro h
  obtain ⟨b, _, hb⟩ := (mem_fourBoundaries _).mp ((Submodule.Quotient.mk_eq_zero _).mp h)
  let v : (augmented Y).X 6 := chainEquiv Y 5 (pushAlong f 5 b)
  have hd : (augmented Y).d 6 5 v = chainEquiv Y 4 (pushAlong f 4 differenceChain) := by
    change (standard Y).d 5 4 (chainEquiv Y 5 (pushAlong f 5 b)) = _
    rw [← chainEquiv_boundary, pushAlong_boundary, hb]
    rfl
  have he : (augmented Y).toCycles 6 5 v = g 1 := by
    apply (ModuleCat.mono_iff_injective ((augmented Y).iCycles 5)).mp inferInstance
    exact (ConcreteCategory.congr_hom ((augmented Y).toCycles_i 6 5) v).trans (hd.trans hg.symm)
  apply hn
  rw [← he]
  exact ConcreteCategory.congr_hom ((augmented Y).toCycles_comp_homologyπ 6 5) v

end
end OMA.FermatFourfold.AffineSkeleton
