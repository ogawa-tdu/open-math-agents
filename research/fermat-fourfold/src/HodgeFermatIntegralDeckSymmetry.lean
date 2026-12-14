import HodgeFermatIntegralKernelGenerators
import HodgeFermatPhamRowSwap
import HodgeFermatInfinityPresentation

/-! Coordinate exchange transports the first-coordinate trace to the diagonal
trace on integral homology. Its rationalization detects an integral affine lift. -/
namespace OMA.FermatFourfold.Pham.IntegralDeck
open CategoryTheory AlgebraicTopology OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles
open OMA.IntegralSingular OMA.SkeletalSupport
noncomputable section

private abbrev Affine := (standardZ lastChart).homology 4
private abbrev Projective := (standardZ cubic).homology 4

/-- Integral homology action of the simultaneous rotation inside the affine chart. -/
abbrev onAffine : Affine →ₗ[ℤ] Affine :=
  (integralFourMap (translateChart Infinity.diagonal)).hom.toIntLinearMap

theorem onAffine_commutes (a : (standardZ lastChart).homology 4) :
    integralToSupported lastChart (onAffine a) =
      moveFourHomology (translateChart Infinity.diagonal) (integralToSupported lastChart a) :=
  integralToSupported_natural _ _

private abbrev D : Projective →ₗ[ℤ] Projective := (integralFourMap Infinity.deck).hom.toIntLinearMap
private abbrev B : Projective →ₗ[ℤ] Projective := (integralFourMap rotateCubic).hom.toIntLinearMap
private abbrev σ : Equiv.Perm (Fin 6) := Equiv.swap 0 (Fin.last 5)
private abbrev exchange := RowSwap.permute σ
private abbrev S : Projective →ₗ[ℤ] Projective := (integralFourMap exchange).hom.toIntLinearMap

private theorem push_comp {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (g : C(Y,Z)) (f : C(X,Y)) (x : (standardZ X).homology 4) :
    integralFourMap g (integralFourMap f x) = integralFourMap (g.comp f) x :=
  (ConcreteCategory.congr_hom (((singularHomologyFunctor AddCommGrpCat 4).obj Zcoeff).map_comp
    (TopCat.ofHom f) (TopCat.ofHom g)) x).symm

private theorem push_id {X : Type} [TopologicalSpace X] (x : (standardZ X).homology 4) :
    integralFourMap (ContinuousMap.id X) x = x :=
  ConcreteCategory.congr_hom (((singularHomologyFunctor AddCommGrpCat 4).obj Zcoeff).map_id
    (TopCat.of X)) x

private theorem exchange_twice (x : Projective) : S (S x) = x := by
  have h : exchange.comp exchange = ContinuousMap.id _ := by
    ext x : 1
    apply Subtype.ext
    funext p
    change x.val (σ (σ p.1), σ (σ p.2)) = x.val p
    simp [σ]
  change integralFourMap exchange (integralFourMap exchange x) = x
  rw [push_comp,h,push_id]

private theorem rotation_three (x : Projective) : B (B (B x)) = x := by
  change integralFourMap rotateCubic (integralFourMap rotateCubic (integralFourMap rotateCubic x)) = x
  rw [push_comp rotateCubic rotateCubic (x := x),push_comp,rotateCubic_three,push_id]

private theorem exchange_rotation : Infinity.deck.comp (exchange.comp rotateCubic) = exchange := by
  ext x : 1
  apply Subtype.ext
  funext ij
  let w (i : Fin 6) := if σ i = 0 then cubicRoot else 1
  have hs (i : Fin 6) : σ i = 0 ↔ i = 5 := by revert i; decide
  have hw (i : Fin 6) : unitWeight Infinity.diagonal i * w i = cubicRoot := by
    simp only [w,hs]
    fin_cases i <;> norm_num [unitWeight,binaryExponent] <;>
      intro h <;> exfalso <;> first | exact h (by decide) | exact (show _ ≠ _ by decide) h
  have hr : cubicRoot * star cubicRoot = 1 := by
    change cubicRoot * (starRingEnd ℂ) cubicRoot = 1
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,primitive_cubicRoot.norm'_eq_one (by decide)]
    norm_num
  change (unitWeight Infinity.diagonal ij.1 * star (unitWeight Infinity.diagonal ij.2)) *
    ((w ij.1 * star (w ij.2))*x.val (σ ij.1,σ ij.2)) = x.val (σ ij.1,σ ij.2)
  calc
    _ = ((unitWeight Infinity.diagonal ij.1 * w ij.1)*star (unitWeight Infinity.diagonal ij.2 * w ij.2))*
        x.val (σ ij.1,σ ij.2) := by simp only [star_mul]; ring
    _ = _ := by rw [hw,hw,hr,one_mul]

private abbrev diagonalTrace (x : Projective) := x + D x + D (D x)
private abbrev firstTrace (x : Projective) := x + B x + B (B x)

private theorem trace_exchange (x : Projective) : diagonalTrace (S x) = S (firstTrace x) := by
  have hc (y : Projective) : D (S (B y)) = S y := by
    change integralFourMap Infinity.deck (integralFourMap exchange (integralFourMap rotateCubic y)) =
      integralFourMap exchange y
    rw [push_comp exchange,push_comp,exchange_rotation]
  have h : D (S x) = S (B (B x)) := by
    have he := hc (B (B x))
    rwa [rotation_three] at he
  change S x + D (S x) + D (D (S x)) = S (x + B x + B (B x))
  rw [h,hc,map_add,map_add]
  abel

private theorem affine_of_integral_trace_zero (x : Projective) (hx : diagonalTrace x = 0) :
    ∃ a : Affine, compactifyIntegral a = x := by
  apply (integral_degree_zero_iff_affine x).mp
  apply affineImage_le_degreeKernel
  rw [Infinity.affine_image_eq_span,Infinity.compactified_span_eq_trace_kernel]
  change Infinity.lastTrace (integralToOfficial x) = 0
  have h := congrArg integralToOfficial hx
  change integralToOfficial (x + D x + D (D x)) = integralToOfficial 0 at h
  rw [map_add,map_add,map_zero] at h
  have hd (y : Projective) : integralToOfficial (D y) = moveFourHomology Infinity.deck (integralToOfficial y) :=
    integralToSupported_natural _ _
  simp only [hd] at h
  exact h

private theorem compactify_rotation (a : Affine) : compactifyIntegral (onAffine a) = D (compactifyIntegral a) := by
  let f := ContinuousMap.inclusion Infinity.affineIncl
  change integralFourMap f (integralFourMap (translateChart Infinity.diagonal) a) =
    integralFourMap Infinity.deck (integralFourMap f a)
  rw [push_comp,push_comp]
  rfl

/-- Conjugating the integral coordinate trace by the exchange of charts
annihilates the compactified diagonal norm. -/
theorem norm_compactify_of_first_trace (h : ∀ a : Affine, firstTrace (compactifyIntegral a) = 0)
    (a : Affine) : compactifyIntegral (a + onAffine a + onAffine (onAffine a)) = 0 := by
  let x := compactifyIntegral a
  have hs : diagonalTrace (S x) = 0 := by rw [trace_exchange,h a,map_zero]
  obtain ⟨b,hb⟩ := affine_of_integral_trace_zero _ hs
  have hz : diagonalTrace x = 0 := by
    calc
      _ = diagonalTrace (S (S x)) := by rw [exchange_twice]
      _ = S (firstTrace (S x)) := trace_exchange _
      _ = 0 := by rw [← hb,h b,map_zero]
  rw [map_add,map_add,compactify_rotation,compactify_rotation,compactify_rotation]
  exact hz

end
end OMA.FermatFourfold.Pham.IntegralDeck
