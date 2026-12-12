import HodgeFermatIntegralPhamCycles
import HodgeSkeletalSupport

namespace OMA.FermatFourfold.Pham
open CategoryTheory AlgebraicTopology OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles OMA.SegreChains
open OMA.IntegralChains OMA.IntegralSingular OMA.SkeletalSupport OMA.SingularComparison
noncomputable section
variable {S T : Type} [TopologicalSpace S] [TopologicalSpace T]

private def zPush (f : C(S,T)) (n : ℕ) : ZChain n S →ₗ[ℤ] ZChain n T :=
  Finsupp.linearCombination ℤ fun s => Finsupp.single (f.comp s) 1

private theorem zPush_single (f : C(S,T)) (n : ℕ) (s : Simplex n S) (q : ℤ) :
    zPush f n (Finsupp.single s q) = Finsupp.single (f.comp s) q := by
  simp [zPush,Finsupp.smul_single]

private theorem rat_zPush (f : C(S,T)) (n : ℕ) (a : ZChain n S) :
    rat (zPush f n a) = pushAlong f n (rat a) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add,ha,hb]
  | single s q => rw [zPush_single,rat_single,rat_single,pushAlong_single]

private theorem chainEquivZ_push (f : C(S,T)) (n : ℕ) (a : ZChain n S) :
    chainEquivZ T n (zPush f n a) = (chainMapZ f).f n (chainEquivZ S n a) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add,ha,hb]
  | single s q =>
    rw [zPush_single,chainEquivZ_single,chainEquivZ_single]
    exact (ConcreteCategory.congr_hom
      (SSet.ι_chainComplexMap_f (sing S) (sing T) (TopCat.toSSet.map (TopCat.ofHom f))
        Zcoeff ((simplexEquiv S n).symm s)) (ULift.up q)).symm

private def zPushCycle (f : C(S,T)) (a : cycles4 S) : cycles4 T := ⟨zPush f 4 a.val,by
  apply rat_injective 3
  rw [rat_boundary,rat_zPush,pushAlong_boundary,← rat_boundary,
    (show zBoundary 3 a.val = 0 from a.property),map_zero,map_zero,map_zero]⟩

private abbrev categoryCycles (S : Type) [TopologicalSpace S] :
    (degreeFourZ S).abLeftHomologyData.K ⟶ (standardZ S).cycles 4 :=
  (degreeFourZ S).abLeftHomologyData.cyclesIso.inv ≫ ((standardZ S).cyclesIsoSc' 5 4 3 (by simp) (by simp)).inv

/-- The categorical cycle corresponding to a finite integer cycle. -/
def singularIntegralCycle (a : cycles4 S) : (standardZ S).cycles 4 :=
  categoryCycles S (cycleEquivZ S a)

theorem singularIntegralCycle_i (a : cycles4 S) :
    (standardZ S).iCycles 4 (singularIntegralCycle a) = chainEquivZ S 4 a.val := by
  have h : categoryCycles S ≫ (standardZ S).iCycles 4 = (degreeFourZ S).abLeftHomologyData.i := by
    rw [categoryCycles,Category.assoc,HomologicalComplex.cyclesIsoSc'_inv_iCycles]
    exact (degreeFourZ S).abLeftHomologyData.cyclesIso_inv_comp_iCycles
  exact ConcreteCategory.congr_hom h (cycleEquivZ S a)

theorem singularIntegralCycle_class (a : cycles4 S) :
    (standardZ S).homologyπ 4 (singularIntegralCycle a) =
      integralHomologyEquiv S ((LinearMap.range (intBoundary4 S)).mkQ a) := by
  let K := standardZ S
  let B := degreeFourZ S
  have h : categoryCycles S ≫ K.homologyπ 4 =
      B.abLeftHomologyData.π ≫ B.abLeftHomologyData.homologyIso.inv ≫ (K.homologyIsoSc' 5 4 3 (by simp) (by simp)).inv := by
    dsimp only [categoryCycles,K,B]
    rw [Category.assoc,← HomologicalComplex.π_homologyIsoSc'_inv,← Category.assoc,
      ← ShortComplex.LeftHomologyData.π_comp_homologyIso_inv,Category.assoc]
  exact ConcreteCategory.congr_hom h (cycleEquivZ S a)

private theorem singularIntegralCycle_map (f : C(S,T)) (a : cycles4 S) :
    HomologicalComplex.cyclesMap (chainMapZ f) 4 (singularIntegralCycle a) =
      singularIntegralCycle (zPushCycle f a) := by
  apply (AddCommGrpCat.mono_iff_injective ((standardZ T).iCycles 4)).mp inferInstance
  have h := ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i (chainMapZ f) 4) (singularIntegralCycle a)
  change (standardZ T).iCycles 4 (HomologicalComplex.cyclesMap (chainMapZ f) 4 (singularIntegralCycle a)) =
    (chainMapZ f).f 4 ((standardZ S).iCycles 4 (singularIntegralCycle a)) at h
  rw [h,singularIntegralCycle_i,singularIntegralCycle_i,← chainEquivZ_push]
  rfl

private abbrev forgetUniv (X : Set S) : C((Set.univ : Set X),X) :=
  ⟨Homeomorph.Set.univ X,(Homeomorph.Set.univ X).continuous⟩

theorem integralToSupported_cycle {X : Set S} (a : cycles4 X) :
    integralToSupported X ((standardZ X).homologyπ 4 (singularIntegralCycle a)) =
      fourCycleClass X (moveFourCycles (forgetUniv X) (ratCycle a)) := by
  rw [singularIntegralCycle_class]
  change (fourHomologyOfHomeomorph (Y := X) (Homeomorph.Set.univ X))
      (ratClass ((integralHomologyEquiv X).symm ((integralHomologyEquiv X) _))) = _
  rw [AddEquiv.symm_apply_apply,ratClass_mk]
  rfl

private theorem forget_zPush {X : Set S} {Y : Set T} (f : C(X,Y)) (a : Chain 4 X) :
    moveChain (forgetUniv Y) 4 (pushAlong f 4 a) = moveChain f 4 (moveChain (forgetUniv X) 4 a) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add,ha,hb]
  | single s q =>
    rw [pushAlong_single,moveChain_single_on _ _ (fun _ => Set.mem_univ _),
      moveChain_single_on _ _ (fun _ => Set.mem_univ _),moveChain_single_on _ _ (fun t => (s t).property)]
    rfl

/-- Changing coefficients commutes with continuous pushforwards from integral
singular homology to the official supported rational fourth homology. -/
theorem integralToSupported_natural {X : Set S} {Y : Set T} (f : C(X,Y))
    (x : (standardZ X).homology 4) :
    integralToSupported Y (HomologicalComplex.homologyMap (chainMapZ f) 4 x) =
      moveFourHomology f (integralToSupported X x) := by
  obtain ⟨w,rfl⟩ := (integralHomologyEquiv X).surjective x
  obtain ⟨a,rfl⟩ := (LinearMap.range (intBoundary4 X)).mkQ_surjective w
  rw [← singularIntegralCycle_class]
  have h := ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality (chainMapZ f) 4) (singularIntegralCycle a)
  change HomologicalComplex.homologyMap (chainMapZ f) 4 ((standardZ X).homologyπ 4 (singularIntegralCycle a)) =
    (standardZ Y).homologyπ 4 (HomologicalComplex.cyclesMap (chainMapZ f) 4 (singularIntegralCycle a)) at h
  rw [h,singularIntegralCycle_map,integralToSupported_cycle,integralToSupported_cycle]
  apply congrArg (fourCycleClass Y)
  apply Subtype.ext
  change moveChain (forgetUniv Y) 4 (rat (zPush f 4 a.val)) = moveChain f 4 (moveChain (forgetUniv X) 4 (rat a.val))
  rw [rat_zPush,forget_zPush]

end
end OMA.FermatFourfold.Pham
