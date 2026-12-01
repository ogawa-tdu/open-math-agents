import HodgeFermatInfinityProjection
import HodgeFermatBettiRealization

/-! Equivariance of the cycle calculation for simultaneous rotation of the
five affine coordinates. The rotation fixes the projection to projective
four-space and permutes the actual labelled simplices. -/
namespace OMA.FermatFourfold.Pham.Infinity

open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles OMA.SegreGeometry OMA.ProjectorCells
open OMA.SegreChains Join
open scoped Kronecker
noncomputable section

abbrev diagonal : Monomial := (1,1,1,1,1)

private theorem weight_first (i : Fin 5) : unitWeight diagonal i.castSucc = cubicRoot := by
  fin_cases i <;> simp [unitWeight,binaryExponent]

private theorem weight_last : unitWeight diagonal (Fin.last 5) = 1 := by rfl

private theorem scaled_first (u : Fin 6 → ℂ) : firstFive (scaled diagonal u) = cubicRoot • firstFive u := by
  funext i
  simp only [firstFive,scaled,weight_first,Pi.smul_apply,smul_eq_mul]

private theorem root_ne : cubicRoot ≠ 0 := by
  intro h
  have e := primitive_cubicRoot.pow_eq_one
  simp [h] at e

private theorem scaled_ne (u : Fin 6 → ℂ) (hu : u ≠ 0) (hc : projPt u ∈ cubic) : scaled diagonal u ≠ 0 := by
  intro h
  have hz : cubicRoot • firstFive u = 0 := (scaled_first u).symm.trans (congrArg firstFive h)
  exact (smul_ne_zero root_ne (firstFive_ne u hu hc)) hz

def deck : C(cubic,cubic) where
  toFun x := ⟨translate diagonal x.val,by
    obtain ⟨u,hu,he,hF⟩ := x.property
    have hn := scaled_ne u hu (he.symm ▸ x.property)
    rw [← he,translate_rep]
    refine ⟨_,hn,rfl,?_⟩
    have hw (i : Fin 6) : (unitWeight diagonal i)^3 = 1 := by
      induction i using Fin.lastCases with
      | last => rw [weight_last,one_pow]
      | cast j => rw [weight_first,primitive_cubicRoot.pow_eq_one]
    simpa only [scaled,mul_pow,hw,one_mul] using hF⟩
  continuous_toFun := by apply Continuous.subtype_mk; exact (ambientTranslate diagonal).continuous.comp continuous_subtype_val

theorem projection_deck : projection.comp deck = projection := by
  ext x : 1
  obtain ⟨u,hu,he,hF⟩ := x.property
  have hd : projPt (scaled diagonal u) = (deck x).val :=
    (translate_rep diagonal u).symm.trans (congrArg (translate diagonal) he)
  apply Subtype.ext
  change (projection (deck x)).val = (projection x).val
  rw [projection_rep (deck x) _ (scaled_ne u hu (he.symm ▸ x.property)) hd,
    projection_rep x u hu he, scaled_first, projector_scale _ root_ne]

theorem deck_three (x : cubic) : deck (deck (deck x)) = x :=
  Subtype.ext (translate_three diagonal x.val)

def shift : Label ≃ Label := Equiv.piCongrRight fun _ => Equiv.addRight (1 : Fin 3)

theorem deck_simplex (a : Label) : (ambientTranslate diagonal).comp (simplex a) = simplex (shift a) := by
  ext t : 1
  change translate diagonal (simplex a t) = simplex (shift a) t
  rw [simplex_rep,simplex_rep,translate_rep]
  apply congrArg projPt
  funext i
  induction i using Fin.lastCases with
  | last =>
    change unitWeight diagonal (Fin.last 5) * (Fin.snoc _ _ : Fin 6 → ℂ) (Fin.last 5) =
      (Fin.snoc _ _ : Fin 6 → ℂ) (Fin.last 5)
    rw [weight_last,one_mul,Fin.snoc_last,Fin.snoc_last]
  | cast i =>
    change unitWeight diagonal i.castSucc * (Fin.snoc _ _ : Fin 6 → ℂ) i.castSucc =
      (Fin.snoc _ _ : Fin 6 → ℂ) i.castSucc
    rw [weight_first,Fin.snoc_castSucc,Fin.snoc_castSucc]
    change cubicRoot * (cubicRoot ^ (a i).val * _) = cubicRoot ^ (a i + 1).val * _
    have e (q : Fin 3) : cubicRoot * cubicRoot^q.val = cubicRoot ^ (q + 1).val := by
      fin_cases q
      · change cubicRoot * cubicRoot^0 = cubicRoot^1; ring
      · change cubicRoot * cubicRoot^1 = cubicRoot^2; ring
      · change cubicRoot * cubicRoot^2 = cubicRoot^0
        linear_combination primitive_cubicRoot.pow_eq_one
    rw [← mul_assoc,e]

theorem deck_realize (f : Label → ℚ) :
    pushAlong (ambientTranslate diagonal) 4 (realize f) = realize (f ∘ shift.symm) := by
  change pushAlong _ 4 (∑ a, Finsupp.single (simplex a) (f a)) =
     ∑ a, Finsupp.single (simplex a) (f (shift.symm a))
  rw [map_sum,← shift.sum_comp (fun a => Finsupp.single (simplex a) (f (shift.symm a)))]
  simp only [pushAlong_single,deck_simplex,Equiv.symm_apply_apply]

def binaryOf (j : Monomial) : BinaryLabel := ![j.1,j.2.1,j.2.2.1,j.2.2.2.1,j.2.2.2.2]

private theorem tuple_binary (j : Monomial) : asTuple (binaryOf j) = j := rfl

private theorem edge_push (j : Binary) (a : Fin 3) :
    ∑ i : Binary, rotation i j * edge i a = edge j (a-1) := by
  have h (q : Fin 3) : q-1 = (![2,0,1] : Fin 3 → Fin 3) q := by fin_cases q <;> decide
  rw [h]
  fin_cases j <;> fin_cases a <;> norm_num [Fin.sum_univ_two,rotation,edge] <;> rfl

private theorem tensor_push (j : Monomial) (a : Label) :
    ∑ i, fiveFactors rotation i j * coefficient (binaryOf i) a =
      coefficient (binaryOf j) (shift.symm a) := by
  let f (k : Fin 5) (i : Binary) := rotation i (binaryOf j k) * edge i (a k)
  have he (i : Monomial) : fiveFactors rotation i j * coefficient (binaryOf i) a =
      f 0 i.1 * (f 1 i.2.1 * (f 2 i.2.2.1 * (f 3 i.2.2.2.1 * f 4 i.2.2.2.2))) := by
    simp only [fiveFactors,coefficient,Fin.prod_univ_succ]
    dsimp [f,binaryOf]
    ring
  rw [Finset.sum_congr rfl (fun i _ => he i)]
  simp only [Fintype.sum_prod_type,← Finset.mul_sum,← Finset.sum_mul]
  change (∑ i, f 0 i) * ((∑ i, f 1 i) * ((∑ i, f 2 i) * ((∑ i, f 3 i) * ∑ i, f 4 i))) = _
  have hs (i : Fin 5) : shift.symm a i = a i - 1 := by
    change a i + -1 = a i - 1
    abel
  simp only [f,edge_push,coefficient,Fin.prod_univ_succ,Fin.prod_univ_zero,mul_one,hs]
  rfl

private def combined (v : AffineModule) : fourCycles cubic := ∑ j, v j • translatedCycle j

private theorem combined_class (v : AffineModule) : fourCycleClass cubic (combined v) = (cycleMap v).val := by
  simp only [combined,map_sum,map_smul,cycleMap,LinearMap.sum_apply,LinearMap.smulRight_apply,
    LinearMap.proj_apply,Submodule.coe_sum,Submodule.coe_smul_of_tower]
  rfl

private def coefficients (v : AffineModule) : Label → ℚ := ∑ j, v j • coefficient (binaryOf j)

private theorem combined_realize (v : AffineModule) : (combined v).val = realize (coefficients v) := by
  have h (j : Monomial) : realize (coefficient (binaryOf j)) = (translatedCycle j).val :=
    realize_signedChamber (binaryOf j)
  simp only [combined,Submodule.coe_sum,Submodule.coe_smul_of_tower,coefficients,map_sum,map_smul,h]

private theorem move_deck (c : fourCycles cubic) :
    (moveFourCycles deck c).val = pushAlong (ambientTranslate diagonal) 4 c.val := by
  classical
  change moveChain deck 4 c.val = _
  have he : (∑ s ∈ c.val.support, Finsupp.single s (c.val s)) = c.val := Finsupp.sum_single _
  rw [← he,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro s hs
  rw [moveChain_single_on _ _ (c.property.1 s (Finsupp.mem_support_iff.mp hs)),pushAlong_single]
  rfl

private def affineCycle (j : Monomial) : fourCycles lastChart :=
  ⟨(translatedCycle j).val,fun s hs t =>
    ⟨(translatedCycle j).property.1 s hs t,translatedCycle_affine j s hs t⟩,(translatedCycle j).property.2⟩

private def affineCombined (v : AffineModule) : fourCycles lastChart := ∑ j, v j • affineCycle j

private theorem affineCombined_val (v : AffineModule) : (affineCombined v).val = (combined v).val := by
  simp only [affineCombined,combined,Submodule.coe_sum,Submodule.coe_smul_of_tower]
  rfl

def affineCycleMap : AffineModule →ₗ[ℚ] FourHomology lastChart :=
  ∑ j : Monomial, (LinearMap.proj j : AffineModule →ₗ[ℚ] ℚ).smulRight
    (fourCycleClass lastChart (affineCycle j))

private theorem affineCombined_class (v : AffineModule) : fourCycleClass lastChart (affineCombined v) =
    affineCycleMap v := by
  simp [affineCombined,affineCycleMap,LinearMap.sum_apply]

theorem affineCycleMap_compactify (v : AffineModule) :
    includeFourHomology (Set.inter_subset_left : lastChart ⊆ cubic) (affineCycleMap v) = (cycleMap v).val := by
  rw [← affineCombined_class,← combined_class]
  apply congrArg (fourCycleClass cubic)
  exact Subtype.ext (affineCombined_val v)

private theorem coefficients_shift (v : AffineModule) :
    coefficients v ∘ shift.symm = coefficients ((fiveFactors rotation).toLin' v) := by
  funext a
  simp only [Function.comp_apply,coefficients,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    Matrix.toLin'_apply,Matrix.mulVec,dotProduct,← tensor_push,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The fivefold Kronecker matrix acts on the official classes by the
geometric deck transformation, for every rational combination of translates. -/
theorem deck_cycleMap (v : AffineModule) :
    moveFourHomology deck (cycleMap v).val = (cycleMap ((fiveFactors rotation).toLin' v)).val := by
  rw [← combined_class,← combined_class]
  apply congrArg (fourCycleClass cubic)
  apply Subtype.ext
  rw [move_deck,combined_realize,deck_realize,coefficients_shift,combined_realize]

theorem deck_affineCycleMap (v : AffineModule) :
    moveFourHomology (translateChart diagonal) (affineCycleMap v) =
      affineCycleMap ((fiveFactors rotation).toLin' v) := by
  rw [← affineCombined_class,← affineCombined_class]
  apply congrArg (fourCycleClass lastChart)
  apply Subtype.ext
  let c := affineCombined v
  have hm : (moveFourCycles (translateChart diagonal) c).val = pushAlong (ambientTranslate diagonal) 4 c.val := by
    classical
    change moveChain (translateChart diagonal) 4 c.val = _
    have he : (∑ s ∈ c.val.support, Finsupp.single s (c.val s)) = c.val := Finsupp.sum_single _
    rw [← he,map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro s hs
    rw [moveChain_single_on _ _ (c.property.1 s (Finsupp.mem_support_iff.mp hs)),pushAlong_single]
    rfl
  change (moveFourCycles _ c).val = _
  rw [hm,show c.val = (combined v).val from affineCombined_val v,combined_realize,
    deck_realize,coefficients_shift,affineCombined_val,combined_realize]

private theorem rotation_square : rotation * rotation = rotationSq := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [rotation,rotationSq,Matrix.mul_apply,Fin.sum_univ_two]

private theorem tensor_square :
    fiveFactors rotationSq = fiveFactors rotation * fiveFactors rotation := by
  simp only [fiveFactors,← Matrix.mul_kronecker_mul,rotation_square]

theorem norm_cycleMap (v : AffineModule) :
    (cycleMap (normProjector.toLin' v)).val =
      (1/3 : ℚ) • ((cycleMap v).val + moveFourHomology deck (cycleMap v).val +
        moveFourHomology deck (moveFourHomology deck (cycleMap v).val)) := by
  rw [deck_cycleMap,deck_cycleMap,normProjector,tensor_square]
  simp only [map_smul,map_add,LinearMap.smul_apply,LinearMap.add_apply,Matrix.toLin'_one,
    LinearMap.id_apply,Matrix.toLin'_mul,LinearMap.comp_apply,Submodule.coe_smul_of_tower,
    Submodule.coe_add]

/-- Any transfer for the cyclic projection satisfying the geometric trace
identity kills the ten diagonal relations on the actual compactified cycles. -/
theorem kills_norm_of_transfer
    (transfer : FourHomology (points 4) →ₗ[ℚ] FourHomology cubic)
    (trace_formula : ∀ x, transfer (moveFourHomology projection x) =
      x + moveFourHomology deck x + moveFourHomology deck (moveFourHomology deck x)) :
    normRelations ≤ LinearMap.ker cycleMap := by
  rintro _ ⟨v,rfl⟩
  apply Subtype.ext
  change (cycleMap (normProjector.toLin' v)).val = 0
  have hp : moveFourHomology projection (cycleMap v).val = 0 :=
    LinearMap.mem_ker.mp (projection_kernel.symm ▸ (cycleMap v).property)
  rw [norm_cycleMap,← trace_formula,hp,map_zero,smul_zero]

theorem mem_norm_of_fixed {v : AffineModule} (hf : (fiveFactors rotation).toLin' v = v) : v ∈ normRelations := by
  refine ⟨v,?_⟩
  simp only [normProjector,tensor_square, map_smul,map_add,LinearMap.smul_apply,LinearMap.add_apply,
    Matrix.toLin'_one,LinearMap.id_apply,Matrix.toLin'_mul,LinearMap.comp_apply,hf]
  module

end
end OMA.FermatFourfold.Pham.Infinity
