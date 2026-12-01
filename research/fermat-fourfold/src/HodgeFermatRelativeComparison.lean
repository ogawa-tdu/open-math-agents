import HodgeFermatSupportRestriction
import HodgeFermatIntersectionNaturality
import HodgeCellularRelative

/-! Realize the localization of supported four-classes through the ordinary
relative singular homology sequence, naturally for inclusions of pairs. -/

namespace OMA.FermatFourfold.IntersectionComparison

open AlgebraicTopology CategoryTheory CategoryTheory.Limits Hatcher.Relative
open OMA.HodgeFourCycles OMA.SingularComparison
noncomputable section

variable {E : Type} [TopologicalSpace E] {A B X Y : Set E}

private abbrev quotientMap (h : A ⊆ X) :=
  HomologicalComplex.homologyMap ((chainComplexFunctorπ coeff).app (TopPair.ofSubsets (X := TopCat.of E) h)) 4

/-- The absolute-to-relative homomorphism in Mathlib coordinates, with the
actual absolute supported group as its source. -/
def relativeClass (h : A ⊆ X) : FourHomology X →ₗ[ℚ] (homologyFunctor coeff 4).obj (TopPair.ofSubsets (X := TopCat.of E) h) :=
  (quotientMap h).hom.comp (supportedHomologyEquiv X).toLinearMap

theorem relativeClass_zero_iff (h : A ⊆ X) (x : FourHomology X) :
    relativeClass h x = 0 ↔ x ∈ LinearMap.range (includeFourHomology h) := by
  let S := pairSequence (TopPair.ofSubsets (X := TopCat.of E) h) coeff 4 3 rfl
  have hex := (pairSequence_exact (TopPair.ofSubsets (X := TopCat.of E) h) coeff 4 3 rfl).exact 0
  constructor
  · intro hz
    obtain ⟨y,hy⟩ := (ShortComplex.moduleCat_exact_iff _).mp hex (supportedHomologyEquiv X x) hz
    refine ⟨(supportedHomologyEquiv A).symm y, (supportedHomologyEquiv X).injective ?_⟩
    rw [supportedHomologyEquiv_inclusion]
    exact (congrArg (HomologicalComplex.homologyMap (rationalSingularMap (ContinuousMap.inclusion h)) 4)
      ((supportedHomologyEquiv A).apply_symm_apply y)).trans hy
  · rintro ⟨y,rfl⟩
    change (quotientMap h) (supportedHomologyEquiv X (includeFourHomology h y)) = 0
    rw [supportedHomologyEquiv_inclusion]
    exact ConcreteCategory.congr_hom ((S.sc (pairSequence_exact _ _ _ _ rfl).toIsComplex 0).zero)
      (supportedHomologyEquiv A y)

theorem relativeClass_inclusion (hA : A ⊆ X) (hB : B ⊆ Y) (hXY : X ⊆ Y) (hAB : A ⊆ B)
    (x : FourHomology X) :
    (homologyFunctor coeff 4).map (pairInclusion hA hB hXY hAB) (relativeClass hA x) =
      relativeClass hB (includeFourHomology hXY x) := by
  let g := pairInclusion hA hB hXY hAB
  change _ = (quotientMap hB) (supportedHomologyEquiv Y (includeFourHomology hXY x))
  rw [supportedHomologyEquiv_inclusion]
  let H := HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.down ℕ) 4
  have e := congrArg H.map ((chainComplexFunctorπ coeff).naturality g)
  simp only [Functor.map_comp] at e
  exact (ConcreteCategory.congr_hom e (supportedHomologyEquiv X x)).symm

/-- A local class on the restricted domain survives in the full supported
relative chain model as soon as the degree-five obstruction along the omitted
intersection vanishes. -/
theorem retain_localized_class (X Q R : Set E) (hQ : IsClosed Q) (hR : IsClosed R)
    (h₅ : IsZero ((homologyFunctor coeff 5).obj (TopPair.ofSubsets (X := TopCat.of E)
      (Set.sdiff_subset : X \ (Q ∩ R) ⊆ X)))) (x : FourHomology (X \ R))
    (hx : OMA.SegreSkeleton.toRel (Set.sdiff_subset : (X \ R) \ Q ⊆ X \ R) x ≠ 0) :
    OMA.SegreSkeleton.toRel (Set.sdiff_subset : X \ Q ⊆ X)
      (includeFourHomology Set.sdiff_subset x) ≠ 0 := by
  intro hz
  let g := pairInclusion (Set.sdiff_subset : (X \ R) \ Q ⊆ X \ R)
    (Set.sdiff_subset : X \ Q ⊆ X) Set.sdiff_subset (fun _ h => ⟨h.1.1,h.2⟩)
  let F := homologyFunctor coeff 4
  haveI : Mono (F.map g) := supported_restriction_mono X Q R hQ hR h₅
  have hzero : relativeClass (Set.sdiff_subset : X \ Q ⊆ X) (includeFourHomology Set.sdiff_subset x) = 0 := by
    rw [relativeClass_zero_iff, OMA.SegreSkeleton.range_inclusion_eq_ker]; exact hz
  have hg : F.map g (relativeClass (Set.sdiff_subset : (X \ R) \ Q ⊆ X \ R) x) = 0 :=
    (relativeClass_inclusion _ _ _ _ x).trans hzero
  have hinj := (ModuleCat.mono_iff_injective (F.map g)).mp inferInstance
  have hl := hinj (hg.trans (map_zero (F.map g).hom).symm)
  have hr := (relativeClass_zero_iff _ x).mp hl
  rw [OMA.SegreSkeleton.range_inclusion_eq_ker] at hr
  exact hx hr

end
end OMA.FermatFourfold.IntersectionComparison
