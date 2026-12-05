import HodgeFermatRelativeComparison

/-! Relative singular classes of supported chains whose boundaries lie in a subspace. -/
namespace OMA.FermatFourfold.Pham.LocalChains
open AlgebraicTopology CategoryTheory CategoryTheory.Limits Hatcher.Relative
open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles OMA.SingularComparison
open OMA.SegreSkeleton OMA.SegreChains IntersectionComparison
noncomputable section
variable {E : Type} [TopologicalSpace E] {A X B Y : Set E}

abbrev pair (h : A ⊆ X) := TopPair.ofSubsets (X := TopCat.of E) h
abbrev K (h : A ⊆ X) := (chainComplexFunctor coeff).obj (pair h)
abbrev HF := homologyFunctor coeff 4
private abbrev liftCarrier (X : Set E) : C(X,(Set.univ : Set X)) :=
  ⟨(Homeomorph.Set.univ X).symm,(Homeomorph.Set.univ X).symm.continuous⟩

def chainClass (h : A ⊆ X) (n : ℕ) : Chain n E →ₗ[ℚ] (K h).X n :=
  (((chainComplexFunctorπ coeff).app (pair h)).f n).hom.comp
    ((chainEquiv X n).toLinearMap.comp (moveChain (liftCarrier X) n))

set_option maxHeartbeats 800000 in
theorem chainClass_boundary (h : A ⊆ X) (n : ℕ) (c : Chain (n+1) E) (hc : ChainIn X c) :
    (K h).d (n+1) n (chainClass h (n+1) c) = chainClass h n (boundary n c) := by
  let π := (chainComplexFunctorπ coeff).app (pair h)
  calc
    _ = π.f n ((standard X).d (n+1) n (chainEquiv X (n+1) (moveChain (liftCarrier X) (n+1) c))) :=
      ConcreteCategory.congr_hom (π.comm (n+1) n) _
    _ = _ := congrArg (π.f n) ((chainEquiv_boundary X n _).symm.trans
      (congrArg (chainEquiv X n) (moveChain_boundary (liftCarrier X) c hc).symm))

theorem chainClass_away (h : A ⊆ X) (n : ℕ) (c : Chain n E) (hc : ChainIn A c) :
    chainClass h n c = 0 := by
  classical
  have e : (∑ s ∈ c.support, Finsupp.single s (c s)) = c := Finsupp.sum_single c
  conv_lhs => rw [← e,map_sum]
  apply Finset.sum_eq_zero
  intro s hs
  let ha := hc s (Finsupp.mem_support_iff.mp hs)
  let hx := fun t => h (ha t)
  change (((chainComplexFunctorπ coeff).app (pair h)).f n) (chainEquiv X n (moveChain _ n _)) = _
  rw [moveChain_single_on _ _ hx,chainEquiv_single]
  let a := imageSimplexOn (liftCarrier A) s ha
  let p := TopPair.toSSetPair.obj (pair h)
  exact ConcreteCategory.congr_hom (p.ιChainComplex_π_f_eq_zero coeff ((simplexEquiv A n).symm a)) _

private def catCycle {C : ChainComplex (ModuleCat ℚ) ℕ} (z : C.X 4) (hz : C.d 4 3 z = 0) : C.cycles 4 :=
  ((C.sc' 5 4 3).moduleCatCyclesIso.inv ≫ (C.cyclesIsoSc' 5 4 3 (by simp) (by simp)).inv)
    (⟨z,hz⟩ : LinearMap.ker (C.sc' 5 4 3).g.hom)

private theorem catCycle_val {C : ChainComplex (ModuleCat ℚ) ℕ} (z : C.X 4) (hz : C.d 4 3 z = 0) :
    C.iCycles 4 (catCycle z hz) = z := by
  have he : ((C.sc' 5 4 3).moduleCatCyclesIso.inv ≫ (C.cyclesIsoSc' 5 4 3 (by simp) (by simp)).inv) ≫
    C.iCycles 4 = (C.sc' 5 4 3).moduleCatLeftHomologyData.i := by
      rw [Category.assoc,HomologicalComplex.cyclesIsoSc'_inv_iCycles]
      exact (C.sc' 5 4 3).moduleCatCyclesIso_inv_iCycles
  exact ConcreteCategory.congr_hom he (⟨z,hz⟩ : LinearMap.ker (C.sc' 5 4 3).g.hom)

private theorem catCycle_map {C D : ChainComplex (ModuleCat ℚ) ℕ} (f : C ⟶ D)
    (z : C.cycles 4) (y : D.X 4) (hy : D.d 4 3 y = 0) (he : f.f 4 (C.iCycles 4 z) = y) :
    HomologicalComplex.homologyMap f 4 (C.homologyπ 4 z) = D.homologyπ 4 (catCycle y hy) := by
  refine (ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality f 4) z).trans ?_
  change D.homologyπ 4 (HomologicalComplex.cyclesMap f 4 z) = _
  apply congrArg (D.homologyπ 4)
  apply (ModuleCat.mono_iff_injective (D.iCycles 4)).mp inferInstance
  exact (ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i f 4) z).trans
    (he.trans (catCycle_val y hy).symm)

/-- The actual relative Mathlib homology class of any supported relative cycle. -/
def ofCycle (h : A ⊆ X) (c : relCycles X A) : HF.obj (pair h) :=
  (K h).homologyπ 4 (catCycle (chainClass h 4 c.val)
    ((chainClass_boundary h 3 c.val c.property.1).trans (chainClass_away h 3 _ c.property.2)))

theorem ofCycle_absolute (h : A ⊆ X) (c : fourCycles X) :
    ofCycle h (toRelCycles X A c) = relativeClass h (fourCycleClass X c) := by
  change _ = HomologicalComplex.homologyMap ((chainComplexFunctorπ coeff).app (pair h)) 4
    (supportedHomologyEquiv X (fourCycleClass X c))
  rw [abstractCycle_class]
  symm
  apply catCycle_map
  apply congrArg (((chainComplexFunctorπ coeff).app (pair h)).f 4)
  exact ConcreteCategory.congr_hom (abstractCycle_underlying X) _

theorem chainClass_natural {F : Type} [TopologicalSpace F] {D T : Set F}
    (hA : A ⊆ X) (hD : D ⊆ T) (g : pair hA ⟶ pair hD)
    (n : ℕ) (c : Chain n E) (hc : ChainIn X c) :
    ((chainComplexFunctor coeff).map g).f n (chainClass hA n c) =
      chainClass hD n (moveChain (TopPair.Hom.fst g).hom n c) := by
  let f : C(X,T) := (TopPair.Hom.fst g).hom
  let e := congrArg (fun ψ => HomologicalComplex.Hom.f ψ n) ((chainComplexFunctorπ coeff).naturality g)
  calc
    _ = ((chainComplexFunctorπ coeff).app (pair hD)).f n
        ((rationalSingularMap f).f n (chainEquiv X n (moveChain (liftCarrier X) n c))) :=
      (ConcreteCategory.congr_hom e _).symm
    _ = _ := congrArg (((chainComplexFunctorπ coeff).app (pair hD)).f n)
      ((push_natural f n (moveChain (liftCarrier X) n c)).symm.trans
        (congrArg (chainEquiv T n) (lift_move f n c hc).symm))

theorem ofCycle_natural {F : Type} [TopologicalSpace F] {D T : Set F}
    (hA : A ⊆ X) (hD : D ⊆ T) (g : pair hA ⟶ pair hD) (c : relCycles X A) (d : relCycles T D)
    (he : d.val = moveChain (TopPair.Hom.fst g).hom 4 c.val) :
    HF.map g (ofCycle hA c) = ofCycle hD d := by
  apply catCycle_map
  exact (congrArg (((chainComplexFunctor coeff).map g).f 4) (catCycle_val (C := K hA) _ _)).trans
    ((chainClass_natural hA hD g 4 c.val c.property.1).trans (congrArg (chainClass hD 4) he.symm))

theorem ofCycle_inclusion (hA : A ⊆ X) (hB : B ⊆ Y) (i : X ⊆ Y) (j : A ⊆ B)
    (c : relCycles X A) (d : relCycles Y B) (he : d.val = c.val) :
    HF.map (pairInclusion hA hB i j) (ofCycle hA c) = ofCycle hB d := by
  apply ofCycle_natural
  change d.val = moveChain (ContinuousMap.inclusion i) 4 c.val
  rw [he]
  have es : (∑ s ∈ c.val.support, Finsupp.single s (c.val s)) = c.val := Finsupp.sum_single _
  conv_lhs => rw [← es]
  conv_rhs => rw [← es,map_sum]
  apply Finset.sum_congr rfl
  intro s hs
  rw [moveChain_single_on _ _ (c.property.1 s (Finsupp.mem_support_iff.mp hs))]
  rfl

theorem ofCycle_eq_of_difference_away (h : A ⊆ X) (c d : relCycles X A)
    (he : ChainIn A (c.val - d.val)) : ofCycle h c = ofCycle h d := by
  have hh := chainClass_away h 4 _ he
  rw [map_sub,sub_eq_zero] at hh
  unfold ofCycle
  congr 1
  apply (ModuleCat.mono_iff_injective ((K h).iCycles 4)).mp inferInstance
  simpa only [catCycle_val] using hh

/-- Two relative cycles have the same pushforward if their transported chains agree.
The ambient spaces of the two sources may differ. -/
theorem ofCycle_maps_eq {F G : Type} [TopologicalSpace F] [TopologicalSpace G]
    {D T : Set F} {N Z : Set G} (hA : A ⊆ X) (hD : D ⊆ T) (hN : N ⊆ Z)
    (f : pair hA ⟶ pair hN) (g : pair hD ⟶ pair hN) (c : relCycles X A) (d : relCycles T D)
    (he : moveChain (TopPair.Hom.fst f).hom 4 c.val = moveChain (TopPair.Hom.fst g).hom 4 d.val) :
    HF.map f (ofCycle hA c) = HF.map g (ofCycle hD d) := by
  let f' := (chainComplexFunctor coeff).map f
  let g' := (chainComplexFunctor coeff).map g
  let u := catCycle (chainClass hA 4 c.val)
    ((chainClass_boundary hA 3 c.val c.property.1).trans (chainClass_away hA 3 _ c.property.2))
  let v := catCycle (chainClass hD 4 d.val)
    ((chainClass_boundary hD 3 d.val d.property.1).trans (chainClass_away hD 3 _ d.property.2))
  refine (ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality f' 4) u).trans
    (Eq.trans ?_ (ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality g' 4) v).symm)
  apply congrArg ((K hN).homologyπ 4)
  apply (ModuleCat.mono_iff_injective ((K hN).iCycles 4)).mp inferInstance
  refine (ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i f' 4) u).trans
    (Eq.trans ?_ (ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i g' 4) v).symm)
  exact (congrArg (f'.f 4) (catCycle_val (C := K hA) _ _)).trans
    ((chainClass_natural hA hN f 4 c.val c.property.1).trans
      ((congrArg (chainClass hN 4) he).trans ((chainClass_natural hD hN g 4 d.val d.property.1).symm.trans
        (congrArg (g'.f 4) (catCycle_val (C := K hD) _ _)).symm)))

end
end OMA.FermatFourfold.Pham.LocalChains
