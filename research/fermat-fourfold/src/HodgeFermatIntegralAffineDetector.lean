import HodgeFermatJoinDetection
import HodgeIntegralSingular
import HodgeFermatIntegralAffineRepresentatives

/-! The oriented first simplex minus the second simplex generates over ℤ.
This controls the integral normalization of a folded affine chamber. -/
namespace OMA.FermatFourfold.AffineSkeleton
open CategoryTheory CategoryTheory.Limits Hatcher.Simplex
open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles OMA.SegreChains OMA.SingularComparison
open OMA.IntegralChains OMA.IntegralSingular
noncomputable section

private abbrev Y := doubleSimplex 4
private abbrev K := (Hatcher.Reduced.augmentedSingularChainComplexFunctor Zcoeff).obj Y

private def orderedDifference : ZChain 4 Y :=
  Finsupp.single (toOrderedDouble.hom.comp (firstCopy 5)) 1 -
    Finsupp.single (toOrderedDouble.hom.comp (secondCopy 5)) 1

private theorem integer_fundamental (n : ℤ) :
    (doubleSimplexFundamentalCycle Zcoeff 4) (ULift.up n) = chainEquivZ Y 4 (n • orderedDifference) := by
  rw [map_zsmul, orderedDifference, map_sub, chainEquivZ_single, chainEquivZ_single, push_first, push_second]
  rw [smul_sub,← map_zsmul,← map_zsmul]
  have hn : n • (ULift.up 1 : ULift ℤ) = ULift.up n := by
    apply ULift.ext
    change n • (1 : ℤ) = n
    simp
  rw [hn]
  rfl

/-- Every closed integer chain on the ordered double differs from an
integer multiple of the oriented two-simplex difference by an integer boundary. -/
theorem folded_double_bounds (z : cycles4 Y) :
    ∃ n : ℤ, ∃ b : ZChain 5 Y, zBoundary 4 b = z.val - n • orderedDifference := by
  let u := chainEquivZ Y 4 z.val
  have hu : K.d 5 4 u = 0 := by
    change (standardZ Y).d 4 3 (chainEquivZ Y 4 z.val) = 0
    rw [← chainEquivZ_boundary,show zBoundary 3 z.val = 0 from z.property,map_zero]
  let c : K.cycles 5 := (K.sc 5).abCyclesIso.inv ⟨u,by
    change K.d 5 ((ComplexShape.down ℕ).next 5) u = 0
    rw [(ComplexShape.down ℕ).next_eq' (show (ComplexShape.down ℕ).Rel 5 4 from rfl)]
    exact hu⟩
  have hc : K.iCycles 5 c = u := (K.sc 5).abCyclesIso_inv_apply_iCycles _
  let g := K.liftCycles (doubleSimplexFundamentalCycle Zcoeff 4) 4 (by simp)
    (doubleSimplexFundamentalCycle_d Zcoeff 4)
  let _ := doubleSimplexFundamentalClass_isIso Zcoeff 4
  obtain ⟨⟨n⟩,hn⟩ := (AddCommGrpCat.epi_iff_surjective (doubleSimplexFundamentalClass Zcoeff 4)).mp
    inferInstance (K.homologyπ 5 c)
  change K.homologyπ 5 (g (ULift.up n)) = K.homologyπ 5 c at hn
  let B := ShortComplex.mk (K.toCycles 6 5) (K.homologyπ 5) (K.toCycles_comp_homologyπ 6 5)
  have hB : B.Exact := B.exact_of_g_is_cokernel (K.homologyIsCokernel 6 5 (by simp))
  have hz : B.g (c - g (ULift.up n)) = 0 := by
    change K.homologyπ 5 (c - g (ULift.up n)) = 0
    rw [map_sub,hn,sub_self]
  obtain ⟨b,hb⟩ := B.ab_exact_iff.mp hB _ hz
  let w : (standardZ Y).X 5 := b
  refine ⟨n,(chainEquivZ Y 5).symm w, (chainEquivZ Y 4).injective ?_⟩
  rw [chainEquivZ_boundary, map_sub, ← integer_fundamental]
  change (standardZ Y).d 5 4 (chainEquivZ Y 5 ((chainEquivZ Y 5).symm w)) = _
  rw [(chainEquivZ Y 5).apply_symm_apply]
  change K.d 6 5 b = _
  have hi := ConcreteCategory.congr_hom (K.toCycles_i 6 5) b
  change K.iCycles 5 (K.toCycles 6 5 b) = K.d 6 5 b at hi
  change K.toCycles 6 5 b = _ at hb
  rw [← hi,hb,map_sub,hc]
  rw [show K.iCycles 5 (g (ULift.up n)) = _ from ConcreteCategory.congr_hom
    (K.liftCycles_i (doubleSimplexFundamentalCycle Zcoeff 4) 4 (by simp)
    (doubleSimplexFundamentalCycle_d Zcoeff 4)) (ULift.up n)]
  rfl

private theorem rat_orderedDifference :
    rat orderedDifference = pushAlong toOrderedDouble.hom 4 differenceChain := by
  simp only [orderedDifference,differenceChain,map_sub,rat_single,pushAlong_single,Int.cast_one]

private theorem ordered_nonboundary (q : ℚ) (b : Chain 5 Y)
    (hb : boundary 4 b = q • rat orderedDifference) : q = 0 := by
  let L := (Hatcher.Reduced.augmentedSingularChainComplexFunctor coeff).obj Y
  let g := L.liftCycles (doubleSimplexFundamentalCycle coeff 4) 4 (by simp)
    (doubleSimplexFundamentalCycle_d coeff 4)
  have hi : L.iCycles 5 (g q) = chainEquiv Y 4 (q • rat orderedDifference) := by
    refine (ConcreteCategory.congr_hom (L.liftCycles_i (doubleSimplexFundamentalCycle coeff 4) 4
      (by simp) (doubleSimplexFundamentalCycle_d coeff 4)) q).trans ?_
    rw [rat_orderedDifference,differenceChain,map_sub,pushAlong_single,pushAlong_single,push_first,push_second,
      smul_sub,Finsupp.smul_single,Finsupp.smul_single,map_sub,chainEquiv_single,chainEquiv_single]
    simp only [smul_eq_mul,mul_one]
    rfl
  let v : L.X 6 := chainEquiv Y 5 b
  have hd : L.d 6 5 v = L.iCycles 5 (g q) := by
    change (standard Y).d 5 4 (chainEquiv Y 5 b) = _
    rw [← chainEquiv_boundary,hb,hi]
  have he : L.toCycles 6 5 v = g q :=
    (ModuleCat.mono_iff_injective (L.iCycles 5)).mp inferInstance
      ((ConcreteCategory.congr_hom (L.toCycles_i 6 5) v).trans hd)
  let _ := doubleSimplexFundamentalClass_isIso coeff 4
  apply (ModuleCat.mono_iff_injective (doubleSimplexFundamentalClass coeff 4)).mp inferInstance
  rw [map_zero]
  change L.homologyπ 5 (g q) = 0
  rw [← he]
  exact ConcreteCategory.congr_hom (L.toCycles_comp_homologyπ 6 5) v

private theorem push_integral {S T : Type} [TopologicalSpace S] [TopologicalSpace T] (f : C(S,T))
    {k : ℕ} (z : ZChain k S) : ∃ w : ZChain k T, rat w = pushAlong f k (rat z) := by
  induction z using Finsupp.induction_linear with
  | zero => exact ⟨0,by simp⟩
  | add a b ha hb =>
    obtain ⟨u,hu⟩ := ha
    obtain ⟨v,hv⟩ := hb
    exact ⟨u+v,by simp only [map_add,hu,hv]⟩
  | single s q => exact ⟨_,by rw [rat_single,rat_single,pushAlong_single]⟩

/-- A chamber coefficient of a rational top cycle with an integral singular
representative is an integer, with the folded double simplex normalized by its
ordered fundamental class. -/
theorem integral_skeleton_coefficient (x : Pham.Join.TopCycles)
    (hz : HasIntegralRepresentative (skeletonClass x)) (a : Pham.Join.Label) :
    ∃ n : ℤ, x.val a = (n : ℚ) := by
  obtain ⟨c,hc,z,hz⟩ := hz
  have hzero : fourCycleClass _ (c - skeletonCycles x) = 0 := by
    rw [map_sub,hc]
    exact sub_self _
  obtain ⟨b,_,hb⟩ := (mem_fourBoundaries _).mp ((Submodule.Quotient.mk_eq_zero _).mp hzero)
  let F (k : ℕ) := (pushAlong toOrderedDouble.hom k).comp (pushAlong (chamberPinch a) k)
  obtain ⟨u,hu⟩ := push_integral (chamberPinch a) z
  obtain ⟨w,hw⟩ := push_integral toOrderedDouble.hom u
  have hval : rat w = F 4 c.val := by rw [hw,hu,hz]; rfl
  have hd (v : Chain 5 (skeleton 5)) : boundary 4 (F 5 v) = F 4 (boundary 4 v) := by
    simp only [F,LinearMap.comp_apply,pushAlong_boundary]
  have hwc : zBoundary 3 w = 0 := by
    apply rat_injective 3
    rw [rat_boundary,hval,map_zero]
    simp only [F,LinearMap.comp_apply,pushAlong_boundary,show boundary 3 c.val = 0 from c.property.2,map_zero]
  obtain ⟨n,d,he⟩ := folded_double_bounds ⟨w,hwc⟩
  have h₁ : boundary 4 (rat d) = rat w - (n : ℚ) • rat orderedDifference := by
    rw [← rat_boundary,he,map_sub,map_smul,Int.cast_smul_eq_zsmul]
  have h₂ : boundary 4 (F 5 b) = rat w - x.val a • rat orderedDifference := by
    rw [hd, hb, hval,rat_orderedDifference]
    change F 4 (c.val - skeletonChain x.val) = _
    rw [map_sub]
    change _ - pushAlong toOrderedDouble.hom 4 (pushAlong (chamberPinch a) 4 (skeletonChain x.val)) = _
    rw [push_chamberPinch,map_smul]
  refine ⟨n,sub_eq_zero.mp (ordered_nonboundary _ (rat d - F 5 b) ?_)⟩
  rw [map_sub,h₁,h₂,sub_smul]
  abel

end
end OMA.FermatFourfold.AffineSkeleton
