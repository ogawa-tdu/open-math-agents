import HodgeCellularSingular
import HodgeProductCapClasses
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance

/-! Homotopy invariance for the rational chains and supported fourth homology of
the official statement. The singular chain homotopy produces its bounding chain
on the target subtype, so its image in the ambient space stays on that carrier. -/

namespace OMA.HodgeFourCycles

open CategoryTheory AlgebraicTopology OMA.SingularComparison OMA.SegreChains
open OMA.S_wp_hodge_conjecture

noncomputable section

variable {S T : Type} [TopologicalSpace S] [TopologicalSpace T]

private abbrev singularMap (f : C(S,T)) : standard S ⟶ standard T :=
  ((singularChainComplexFunctor (ModuleCat ℚ)).obj coeff).map (TopCat.ofHom f)

private theorem chainEquiv_push (f : C(S,T)) (n : ℕ) (a : Chain n S) :
    chainEquiv T n (pushAlong f n a) = (singularMap f).f n (chainEquiv S n a) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single s q =>
    rw [pushAlong_single, chainEquiv_single, chainEquiv_single]
    exact (ConcreteCategory.congr_hom
      (SSet.ι_chainComplexMap_f (sing S) (sing T) (TopCat.toSSet.map (TopCat.ofHom f))
        coeff ((simplexEquiv S n).symm s)) q).symm

/-- The two images of a rational four-cycle differ by the boundary of a five-chain. -/
theorem homotopy_bounds_push_sub {f g : C(S,T)} (H : f.Homotopy g)
    (a : Chain 4 S) (ha : boundary 3 a = 0) :
    ∃ b : Chain 5 T, boundary 4 b = pushAlong f 4 a - pushAlong g 4 a := by
  let K : Homotopy (singularMap f) (singularMap g) := TopCat.Homotopy.singularChainComplexFunctorObjMap
    (f := TopCat.ofHom f) (g := TopCat.ofHom g) H coeff
  let z := chainEquiv S 4 a
  have hz : (standard S).d 4 3 z = 0 := by
    rw [← chainEquiv_boundary, ha, map_zero]
  let b : (standard T).X 5 := K.hom 4 5 z
  refine ⟨(chainEquiv T 5).symm b, (chainEquiv T 4).injective ?_⟩
  rw [chainEquiv_boundary, (chainEquiv T 5).apply_symm_apply b, map_sub, chainEquiv_push, chainEquiv_push]
  have h := K.comm 4
  rw [dNext_eq _ (show (ComplexShape.down ℕ).Rel 4 3 from rfl),
    prevD_eq _ (show (ComplexShape.down ℕ).Rel 5 4 from rfl)] at h
  have ev := ConcreteCategory.congr_hom h z
  change (singularMap f).f 4 z =
    (K.hom 3 4) ((standard S).d 4 3 z) + (standard T).d 5 4 b + (singularMap g).f 4 z at ev
  rw [hz, map_zero, zero_add] at ev
  exact eq_sub_of_add_eq ev.symm

variable {X : Set S} {Y : Set T}

private def asCarrier (X : Set S) : C(X, (Set.univ : Set X)) :=
  ⟨fun x => ⟨x, Set.mem_univ _⟩, continuous_id.subtype_mk _⟩

private theorem push_carrier_move (f : C(X,Y)) (n : ℕ) (a : Chain n S) (ha : ChainIn X a) :
    pushAlong (⟨Subtype.val, continuous_subtype_val⟩ : C(Y,T)) n
      (pushAlong f n (moveChain (asCarrier X) n a)) = moveChain f n a := by
  classical
  have e : (∑ s ∈ a.support, Finsupp.single s (a s)) = a := Finsupp.sum_single a
  conv_lhs => rw [← e, map_sum, map_sum, map_sum]
  conv_rhs => rw [← e, map_sum]
  apply Finset.sum_congr rfl
  intro s hs
  have hsX := ha s (Finsupp.mem_support_iff.mp hs)
  rw [moveChain_single_on _ _ hsX, pushAlong_single, pushAlong_single, moveChain_single_on _ _ hsX]
  rfl

/-- Homotopic maps of carriers induce the same map on the official homology quotient. -/
theorem moveFourHomology_homotopy {f g : C(X,Y)} (H : f.Homotopy g) :
    moveFourHomology f = moveFourHomology g := by
  apply LinearMap.ext
  intro x
  obtain ⟨c, rfl⟩ := (fourBoundaries X).mkQ_surjective x
  apply (fourCycleClass_eq_iff (moveFourCycles f c) (moveFourCycles g c)).mpr
  let a := moveChain (asCarrier X) 4 c.val
  have ha : boundary 3 a = 0 := by
    rw [show boundary 3 a = moveChain (asCarrier X) 3 (boundary 3 c.val) from
      (moveChain_boundary _ _ c.property.1).symm, show boundary 3 c.val = 0 from c.property.2, map_zero]
  obtain ⟨b, hb⟩ := homotopy_bounds_push_sub H a ha
  let incl : C(Y,T) := ⟨Subtype.val, continuous_subtype_val⟩
  refine ⟨pushAlong incl 5 b, pushAlong_supported incl (X := Set.univ)
    (fun y _ => y.property) _ (fun _ _ _ => Set.mem_univ _), ?_⟩
  rw [pushAlong_boundary, hb, map_sub]
  exact congrArg₂ (· - ·) (push_carrier_move f 4 c.val c.property.1)
    (push_carrier_move g 4 c.val c.property.1)

end
end OMA.HodgeFourCycles
