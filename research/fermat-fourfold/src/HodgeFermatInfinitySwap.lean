import HodgeFermatInfinitySequence
import HodgeFermatBettiRotations

/-! Exchanging the first and last coordinates turns the projective diagonal
norm into the ordinary first-coordinate norm. This kills the diagonal norm
on the compactified Pham classes once the affine classes span their chart. -/
namespace OMA.FermatFourfold.Pham.Infinity

open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles OMA.SegreChains Hatcher.Relative
noncomputable section

private abbrev σ : Equiv.Perm (Fin 6) := Equiv.swap 0 (Fin.last 5)
private def exchange : C(cubic,cubic) :=
  ⟨StandardPlaneNormal.permCubic σ,(StandardPlaneNormal.permCubic σ).continuous⟩
private abbrev S := moveFourHomology exchange
private abbrev B := rotateFourHomology
private abbrev A := moveFourHomology deck

private theorem involution (x : FourHomology cubic) : S (S x) = x := by
  have h : exchange.comp exchange = ContinuousMap.id _ := by
    ext x : 1
    apply Subtype.ext
    funext ij
    change x.val (σ (σ ij.1),σ (σ ij.2)) = x.val ij
    simp [σ]
  rw [moveFourHomology_comp,h,moveFourHomology_id]

private theorem cancel_rotation : deck.comp (exchange.comp rotateCubic) = exchange := by
  ext x : 1
  apply Subtype.ext
  funext ij
  let w (i : Fin 6) := if σ i = 0 then cubicRoot else 1
  have hs (i : Fin 6) : σ i = 0 ↔ i = 5 := by revert i; decide
  have hw (i : Fin 6) : unitWeight diagonal i * w i = cubicRoot := by
    simp only [w,hs]
    fin_cases i <;> norm_num [unitWeight,binaryExponent] <;>
      intro h <;> exfalso <;> first | exact h (by decide) | exact (show _ ≠ _ by decide) h
  have hr : cubicRoot * star cubicRoot = 1 := by
    change cubicRoot * (starRingEnd ℂ) cubicRoot = 1
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,primitive_cubicRoot.norm'_eq_one (by decide)]
    norm_num
  change (unitWeight diagonal ij.1 * star (unitWeight diagonal ij.2)) *
    ((w ij.1 * star (w ij.2))*x.val (σ ij.1,σ ij.2)) = x.val (σ ij.1,σ ij.2)
  calc
    _ = ((unitWeight diagonal ij.1 * w ij.1)*star (unitWeight diagonal ij.2 * w ij.2))*
        x.val (σ ij.1,σ ij.2) := by
      simp only [star_mul]; ring
    _ = _ := by rw [hw,hw,hr,one_mul]

private theorem hom_cancel (x : FourHomology cubic) : A (S (B x)) = S x := by
  unfold B rotateFourHomology
  rw [moveFourHomology_comp exchange,moveFourHomology_comp deck,cancel_rotation]

private def firstTrace : FourHomology cubic →ₗ[ℚ] FourHomology cubic :=
  LinearMap.id + B + B.comp B
/-- The unnormalized geometric diagonal norm on the official fourth homology. -/
def lastTrace : FourHomology cubic →ₗ[ℚ] FourHomology cubic :=
  LinearMap.id + A + A.comp A

private theorem trace_swap (x : FourHomology cubic) : lastTrace (S x) = S (firstTrace x) := by
  have h : A (S x) = S (B (B x)) := by
    have e := hom_cancel (B (B x))
    rwa [rotateFourHomology_three] at e
  change S x + A (S x) + A (A (S x)) = S (x + B x + B (B x))
  rw [h,hom_cancel,map_add,map_add]
  abel

private theorem move_first (c : fourCycles cubic) : (moveFourCycles rotateCubic c).val =
    pushAlong (ambientTranslate (unitMonomial 0)) 4 c.val := by
  classical
  change moveChain rotateCubic 4 c.val = _
  have he : (∑ s ∈ c.val.support, Finsupp.single s (c.val s)) = c.val := Finsupp.sum_single _
  rw [← he,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro s hs
  rw [moveChain_single_on _ _ (c.property.1 s (Finsupp.mem_support_iff.mp hs)),pushAlong_single]
  congr 1
  ext t : 1
  funext ij
  have hw (i : Fin 6) : unitWeight (unitMonomial 0) i = if i = 0 then cubicRoot else 1 := by
    fin_cases i <;> norm_num [unitWeight,unitMonomial,binaryExponent]
  change _ = (unitWeight _ ij.1 * star (unitWeight _ ij.2)) * s t ij
  rw [hw,hw]
  rfl

private theorem firstTrace_class (j : Monomial) : firstTrace (translatedClass j).val = 0 := by
  let c := translatedCycle j
  let b := moveFourCycles rotateCubic c
  have he : c + b + moveFourCycles rotateCubic b = 0 := by
    apply Subtype.ext
    change c.val + b.val + (moveFourCycles rotateCubic b).val = 0
    rw [move_first b,show b.val = _ from move_first c]
    exact coordinateNorm_translatedCycle 0 j
  have h := congrArg (fourCycleClass cubic) he
  rw [map_add,map_add,map_zero] at h
  exact h

private theorem firstTrace_cycleMap (v : AffineModule) : firstTrace (cycleMap v).val = 0 := by
  simp only [cycleMap,LinearMap.sum_apply,LinearMap.smulRight_apply,LinearMap.proj_apply,
    Submodule.coe_sum,Submodule.coe_smul_of_tower,map_sum,map_smul,firstTrace_class,smul_zero,Finset.sum_const_zero]

private theorem affine_of_trace_zero
    (relative_fixed : ∀ z : infinityHomology, ((homologyFunctor OMA.SingularComparison.coeff 4).map pairDeck) z = z)
    (x : FourHomology cubic) (hx : lastTrace x = 0) : x ∈ LinearMap.range (includeFourHomology affineIncl) := by
  apply (IntersectionComparison.relativeClass_zero_iff affineIncl x).mp
  change x + A x + A (A x) = 0 at hx
  have h := congrArg (IntersectionComparison.relativeClass affineIncl) hx
  simp only [map_add,map_zero,relativeClass_deck,relative_fixed] at h
  have hz : (3:ℚ) • IntersectionComparison.relativeClass affineIncl x = 0 := by
    calc
      _ = _ + _ + _ := by module
      _ = 0 := h
  exact (smul_eq_zero.mp hz).resolve_left (by norm_num)

/-- The affine factor norm on the exchanged chart kills the diagonal norm
of each projective Pham combination. -/
theorem kills_norm_of_affine_spanning (spans : Function.Surjective affineCycleMap)
    (relative_fixed : ∀ z : infinityHomology, ((homologyFunctor OMA.SingularComparison.coeff 4).map pairDeck) z = z) :
    normRelations ≤ LinearMap.ker cycleMap := by
  rintro _ ⟨v,rfl⟩
  let x := (cycleMap v).val
  have hx : lastTrace (S x) = 0 := by rw [trace_swap,firstTrace_cycleMap,map_zero]
  obtain ⟨a,ha⟩ := affine_of_trace_zero relative_fixed (S x) hx
  obtain ⟨w,rfl⟩ := spans a
  rw [affineCycleMap_compactify] at ha
  have hz : lastTrace x = 0 := by
    calc
      _ = lastTrace (S (S x)) := by rw [involution]
      _ = S (firstTrace (S x)) := trace_swap _
      _ = 0 := by rw [← ha,firstTrace_cycleMap,map_zero]
  apply Subtype.ext
  change (cycleMap (normProjector.toLin' v)).val = 0
  rw [norm_cycleMap]
  change (1/3 : ℚ) • lastTrace x = 0
  rw [hz,smul_zero]

theorem affine_image_eq_trace_kernel_of_spanning (spans : Function.Surjective affineCycleMap)
    (relative_fixed : ∀ z : infinityHomology, ((homologyFunctor OMA.SingularComparison.coeff 4).map pairDeck) z = z) :
    LinearMap.range (includeFourHomology affineIncl) = LinearMap.ker lastTrace := by
  apply le_antisymm _ (fun _ hx => affine_of_trace_zero relative_fixed _ hx)
  rintro _ ⟨a,rfl⟩
  obtain ⟨v,rfl⟩ := spans a
  rw [affineCycleMap_compactify]
  have h := kills_norm_of_affine_spanning spans relative_fixed
    (show normProjector.toLin' v ∈ normRelations from ⟨v,rfl⟩)
  have e := congrArg Subtype.val (LinearMap.mem_ker.mp h)
  rw [norm_cycleMap] at e
  change (1/3 : ℚ) • lastTrace (cycleMap v).val = 0 at e
  exact (smul_eq_zero.mp e).resolve_left (by norm_num)

end
end OMA.FermatFourfold.Pham.Infinity
