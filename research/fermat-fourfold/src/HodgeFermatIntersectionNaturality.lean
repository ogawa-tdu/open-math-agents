import HodgeSupportedHomotopy

/-! Naturality of the rational comparison on the official fourth homology. -/
namespace OMA.SingularComparison

open CategoryTheory AlgebraicTopology OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles OMA.SegreChains
noncomputable section

variable {S T : Type} [TopologicalSpace S] [TopologicalSpace T]

/-- The rational singular chain map induced by a continuous map of carriers. -/
abbrev rationalSingularMap (f : C(S,T)) : standard S ⟶ standard T :=
  ((singularChainComplexFunctor (ModuleCat ℚ)).obj coeff).map (TopCat.ofHom f)

private theorem push_natural (f : C(S,T)) (n : ℕ) (a : Chain n S) :
    chainEquiv T n (pushAlong f n a) = (rationalSingularMap f).f n (chainEquiv S n a) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add,ha,hb]
  | single s q =>
    rw [pushAlong_single,chainEquiv_single,chainEquiv_single]
    exact (ConcreteCategory.congr_hom
      (SSet.ι_chainComplexMap_f (sing S) (sing T) (TopCat.toSSet.map (TopCat.ofHom f))
        coeff ((simplexEquiv S n).symm s)) q).symm

private abbrev liftCarrier (A : Set S) : C(A, (Set.univ : Set A)) :=
  ⟨(Homeomorph.Set.univ A).symm,(Homeomorph.Set.univ A).symm.continuous⟩

private theorem lift_move {X : Set S} {Y : Set T} (f : C(X,Y)) (n : ℕ)
    (a : Chain n S) (ha : ChainIn X a) :
    moveChain (liftCarrier Y) n (moveChain f n a) =
      pushAlong f n (moveChain (liftCarrier X) n a) := by
  classical
  rw [moveChain_comp _ _ _ ha]
  have e : (∑ s ∈ a.support, Finsupp.single s (a s)) = a := Finsupp.sum_single a
  conv_lhs => rw [← e,map_sum]
  conv_rhs => rw [← e,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro s hs
  have h := ha s (Finsupp.mem_support_iff.mp hs)
  rw [moveChain_single_on _ _ h,moveChain_single_on _ _ h,pushAlong_single]
  rfl

private abbrev concreteCycle (X : Set S) (c : fourCycles X) :
    (degreeFour X).moduleCatLeftHomologyData.K :=
  cycleEquiv X (moveFourCycles (liftCarrier X) c)

private def abstractCycleMap (U : Type) [TopologicalSpace U] :
    (degreeFour U).moduleCatLeftHomologyData.K ⟶ (standard U).cycles 4 :=
  (degreeFour U).moduleCatCyclesIso.inv ≫ ((standard U).cyclesIsoSc' 5 4 3 (by simp) (by simp)).inv

private theorem abstractCycle_underlying (U : Type) [TopologicalSpace U] :
    abstractCycleMap U ≫ (standard U).iCycles 4 = (degreeFour U).moduleCatLeftHomologyData.i := by
  unfold abstractCycleMap
  rw [Category.assoc,HomologicalComplex.cyclesIsoSc'_inv_iCycles]
  exact (degreeFour U).moduleCatCyclesIso_inv_iCycles

private theorem abstractCycle_class (X : Set S) (c : fourCycles X) :
    supportedHomologyEquiv X (fourCycleClass X c) =
      (standard X).homologyπ 4 (abstractCycleMap X (concreteCycle X c)) := by
  let K := standard X
  let B := degreeFour X
  have h : abstractCycleMap X ≫ K.homologyπ 4 =
      B.moduleCatLeftHomologyData.π ≫ B.moduleCatHomologyIso.inv ≫
        (K.homologyIsoSc' 5 4 3 (by simp) (by simp)).inv := by
    dsimp only [abstractCycleMap,K,B]
    rw [Category.assoc,← HomologicalComplex.π_homologyIsoSc'_inv,← Category.assoc,
      ShortComplex.moduleCatCyclesIso_inv_π,Category.assoc]
  exact (ConcreteCategory.congr_hom h (concreteCycle X c)).symm

private theorem abstractCycle_move {X : Set S} {Y : Set T} (f : C(X,Y)) (c : fourCycles X) :
    abstractCycleMap Y (concreteCycle Y (moveFourCycles f c)) =
      HomologicalComplex.cyclesMap (rationalSingularMap f) 4
        (abstractCycleMap X (concreteCycle X c)) := by
  apply (ModuleCat.mono_iff_injective ((standard Y).iCycles 4)).mp inferInstance
  have lh := ConcreteCategory.congr_hom (abstractCycle_underlying Y) (concreteCycle Y (moveFourCycles f c))
  have rh := ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i (rationalSingularMap f) 4)
    (abstractCycleMap X (concreteCycle X c))
  have sr := ConcreteCategory.congr_hom (abstractCycle_underlying X) (concreteCycle X c)
  refine lh.trans ((Eq.trans ?_ (congrArg ((rationalSingularMap f).f 4) sr.symm)).trans rh.symm)
  change chainEquiv Y 4 (moveChain (liftCarrier Y) 4 (moveChain f 4 c.val)) =
    (rationalSingularMap f).f 4 (chainEquiv X 4 (moveChain (liftCarrier X) 4 c.val))
  rw [lift_move _ _ _ c.property.1,push_natural]

/-- The pre-existing comparison intertwines pushforward on official supported
four-chains with the categorical map on rational singular homology. -/
theorem supportedHomologyEquiv_natural {X : Set S} {Y : Set T} (f : C(X,Y)) (x : FourHomology X) :
    supportedHomologyEquiv Y (moveFourHomology f x) =
      HomologicalComplex.homologyMap (rationalSingularMap f) 4 (supportedHomologyEquiv X x) := by
  obtain ⟨c,rfl⟩ := (fourBoundaries X).mkQ_surjective x
  change supportedHomologyEquiv Y (fourCycleClass Y (moveFourCycles f c)) =
    HomologicalComplex.homologyMap (rationalSingularMap f) 4 (supportedHomologyEquiv X (fourCycleClass X c))
  rw [abstractCycle_class,abstractCycle_class,abstractCycle_move]
  exact (ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality (rationalSingularMap f) 4)
    (abstractCycleMap X (concreteCycle X c))).symm

theorem supportedHomologyEquiv_inclusion {X Y : Set S} (h : X ⊆ Y) (x : FourHomology X) :
    supportedHomologyEquiv Y (includeFourHomology h x) =
      HomologicalComplex.homologyMap (rationalSingularMap (ContinuousMap.inclusion h)) 4
        (supportedHomologyEquiv X x) := by
  exact (congrArg (supportedHomologyEquiv Y) (moveFourHomology_inclusion h x).symm).trans
    (supportedHomologyEquiv_natural (ContinuousMap.inclusion h) x)

end
end OMA.SingularComparison
