import HodgeFermatIntegralKernelGenerators
import HodgeFermatBettiRotations

/-! The first-coordinate trace vanishes on the actual integral homology
coming from the affine chart, before passing to rational coefficients. -/
namespace OMA.FermatFourfold.Pham
open CategoryTheory AlgebraicTopology OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles OMA.SegreChains
open OMA.IntegralSingular AffineSkeleton
noncomputable section

abbrev integralFirstRotate := (integralFourMap rotateCubic).hom.toIntLinearMap

private abbrev firstChart := translateChart (unitMonomial 0)
private abbrev B := (integralFourMap firstChart).hom.toIntLinearMap
private abbrev A := (standardZ lastChart).homology 4

private theorem move_first_chart (c : fourCycles lastChart) :
    (moveFourCycles firstChart c).val = pushAlong (ambientTranslate (unitMonomial 0)) 4 c.val := by
  change moveChain firstChart 4 c.val = _
  have he : (∑ s ∈ c.val.support, Finsupp.single s (c.val s)) = c.val := Finsupp.sum_single _
  rw [← he,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro s hs
  rw [moveChain_single_on _ _ (c.property.1 s (Finsupp.mem_support_iff.mp hs)),pushAlong_single]
  rfl

private theorem affine_basis_trace (j : Monomial) :
    integralAffinePhamBasis j + B (integralAffinePhamBasis j) + B (B (integralAffinePhamBasis j)) = 0 := by
  let c : fourCycles lastChart := ⟨(translatedCycle j).val,
    (fun s hs t => ⟨(translatedCycle j).property.1 s hs t,translatedCycle_affine j s hs t⟩),
    (translatedCycle j).property.2⟩
  let d := moveFourCycles firstChart c
  have he : c + d + moveFourCycles firstChart d = 0 := by
    apply Subtype.ext
    change c.val + d.val + (moveFourCycles firstChart d).val = 0
    rw [move_first_chart d,show d.val = _ from move_first_chart c]
    exact coordinateNorm_translatedCycle 0 j
  have hclass : integralToSupported lastChart (integralAffinePhamBasis j) = fourCycleClass lastChart c := by
    rw [integralAffinePhamBasis_apply]
    exact integralToSupported_classIn _ j c rfl
  have hn (a : A) : integralToSupported lastChart (B a) =
      moveFourHomology firstChart (integralToSupported lastChart a) := integralToSupported_natural _ _
  apply integralToSupported_affine_injective
  rw [map_add,map_add,map_zero,hn,hn,hn,hclass]
  have eqn := congrArg (fourCycleClass lastChart) he
  rw [map_add,map_add,map_zero] at eqn
  exact eqn

private theorem affine_trace (a : A) : a + B a + B (B a) = 0 := by
  let g : A →ₗ[ℤ] A := LinearMap.id + B + B.comp B
  have hg : g = 0 := integralAffinePhamBasis.ext fun j => affine_basis_trace j
  exact LinearMap.congr_fun hg a

private theorem compactify_rotate (a : A) : integralFirstRotate (compactifyIntegral a) = compactifyIntegral (B a) := by
  let i := ContinuousMap.inclusion Infinity.affineIncl
  have e : rotateCubic.comp i = i.comp firstChart := by
    ext x : 1
    apply Subtype.ext
    funext ij
    have hw (k : Fin 6) : unitWeight (unitMonomial 0) k = if k = 0 then cubicRoot else 1 := by
      fin_cases k <;> norm_num [unitWeight,unitMonomial,binaryExponent]
    change ((if ij.1 = 0 then cubicRoot else 1) * star (if ij.2 = 0 then cubicRoot else 1)) * x.val ij =
      (unitWeight _ ij.1 * star (unitWeight _ ij.2)) * x.val ij
    rw [hw,hw]
  let H := (singularHomologyFunctor AddCommGrpCat 4).obj Zcoeff
  have comp {S T U : Type} [TopologicalSpace S] [TopologicalSpace T] [TopologicalSpace U]
      (g : C(T,U)) (f : C(S,T)) (y : (standardZ S).homology 4) :
      integralFourMap g (integralFourMap f y) = integralFourMap (g.comp f) y :=
    (ConcreteCategory.congr_hom (H.map_comp (TopCat.ofHom f) (TopCat.ofHom g)) y).symm
  change integralFourMap rotateCubic (integralFourMap i a) = integralFourMap i (integralFourMap firstChart a)
  rw [comp,comp,e]

/-- The sum of the three first-coordinate translates of any compactified
integral affine class vanishes in integral projective homology. -/
theorem integral_first_trace (a : (standardZ lastChart).homology 4) :
    let x := compactifyIntegral a
    x + integralFirstRotate x + integralFirstRotate (integralFirstRotate x) = 0 := by
  dsimp only
  rw [compactify_rotate,compactify_rotate,← map_add,← map_add,affine_trace,map_zero]

end
end OMA.FermatFourfold.Pham
