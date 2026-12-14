import HodgeFermatPhamAuxiliaryResidues
import HodgeFermatPhamCanonicalSigns
import HodgeFermatPhamPairCovariance
import HodgeFermatPhamChartUndo

/-! The 672 auxiliary-plane evaluations and the integral plane lattice
inside rational fourth homology of the Fermat cubic. -/
namespace OMA.FermatFourfold.Pham
open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles PlaneTransport AffineSkeleton
noncomputable section

namespace AuxiliarySigns

private theorem aux_slot (i : Fin 21) (v : StandardPlane.Vec) (k : Fin 6) :
    normalizeVector (auxiliaryPlane i) v k = cubicRoot ^ auxExp i k * v (slot i k) := by
  fin_cases k <;> rfl

private theorem canonical_slot (e : Fin 3 → Fin 3) (v : StandardPlane.Vec) (k : Fin 6) :
    normalizeVector (CanonicalSigns.plane e) v k =
      cubicRoot ^ canonicalExp e k * v ((yangYuCoordinates 0).1 k) := by
  fin_cases k <;> rfl

private theorem root_ne : cubicRoot ≠ 0 := primitive_cubicRoot.ne_zero (by decide)

private theorem canonical_ne (e : Fin 3 → Fin 3) {v : StandardPlane.Vec} (hv : v ≠ 0) :
    normalizeVector (CanonicalSigns.plane e) v ≠ 0 := by
  intro h
  apply hv
  funext k
  obtain ⟨l,rfl⟩ := (yangYuPlane 0).order.surjective k
  have he := congrFun h l
  rw [canonical_slot,Pi.zero_apply] at he
  exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ root_ne)

private theorem power_mod (n : ℕ) : cubicRoot ^ (n % 3) = cubicRoot ^ n := by
  conv => rhs; rw [← Nat.mod_add_div n 3, pow_add, pow_mul, primitive_cubicRoot.pow_eq_one,
    one_pow, mul_one]

private theorem undo_ne (j : Monomial) {v : StandardPlane.Vec} (hv : v ≠ 0) :
    (fun k => cubicRoot ^ ChartUndo.exponent j k * v (ChartUndo.slot k)) ≠ 0 := by
  intro h
  apply hv
  funext k
  obtain ⟨l,rfl⟩ := (show Function.Surjective ChartUndo.slot by decide) k
  exact (mul_eq_zero.mp (congrFun h l)).resolve_left (pow_ne_zero _ root_ne)

/-- Pull each auxiliary test back to the canonical three pairs, keeping
the permutation on the five non-anchor coordinates explicit. -/
theorem transport (j : Monomial) (i : Fin 21) (x : FourHomology cubic) :
    auxiliaryEvaluation i (moveFourHomology (ChartUndo.fromOrdered j) x) =
    (CanonicalSigns.plane (phases i j)).intersectionFunctional
      (moveFourHomology (RowSwap.permute (RowTransport.wordPerm (swaps i))) x) := by
  simp only [auxiliaryEvaluation,PlaneData.intersectionFunctional,LinearMap.comp_apply,
    moveFourHomology_comp]
  refine Covariance.compare_perm (fun r => cubicRoot ^ weightExp i j r)
    (fun r => ?_) (pairs i) (paired i) _ _ ?_ x
  · rw [← pow_mul,Nat.mul_comm,pow_mul,primitive_cubicRoot.pow_eq_one,one_pow]
  intro y
  obtain ⟨v,hv,he,_⟩ := y.property
  let σ := RowTransport.wordPerm (swaps i)
  have hp : (fun k => v (σ k)) ≠ 0 := by
    intro hh
    apply hv
    funext k
    obtain ⟨l,rfl⟩ := σ.surjective k
    exact congrFun hh l
  refine ⟨_,canonical_ne (phases i j) hp,
    (normalize_rep _ _ hp (RowSwap.permute_rep σ y he).symm).symm,?_⟩
  simp only [ContinuousMap.comp_apply]
  rw [normalize_rep _ _ (undo_ne j hv) (ChartUndo.fromOrdered_rep j y he).symm]
  apply congrArg projPt
  funext k
  rw [aux_slot,canonical_slot,← mul_assoc,← pow_add,← mul_assoc]
  change cubicRoot ^ total i j k * v (ChartUndo.slot (slot i k)) =
    (cubicRoot ^ weightExp i j (RowTransport.block k) *
      cubicRoot ^ canonicalExp (phases i j) (pairs i k)) *
        v (σ ((yangYuCoordinates 0).1 (pairs i k)))
  have hs : ChartUndo.slot (slot i k) = σ ((yangYuCoordinates 0).1 (pairs i k)) :=
    (slot_certificate i).2 k
  rw [← pow_add,← power_mod (total i j k),exp_certificate,power_mod,hs]

/-- The complete geometric matrix in the original affine basis. -/
theorem auxiliary_intersection (j : Monomial) (i : Fin 21) :
    auxiliaryEvaluation i (integralToOfficial (compactifyIntegral (integralAffinePhamBasis j))) =
      (column j i : ℚ) := by
  have h := transport j i (dsOrderedClass false)
  rw [ChartUndo.fromOrdered_class,map_neg,RowTransport.permute_word _ (slot_certificate i).1,
    map_smul,smul_eq_mul,CanonicalSigns.evaluation] at h
  rw [neg_eq_iff_eq_neg.mp h]
  change _ = ((-((-1 : ℤ) ^ (swaps i).length *
    (CanonicalSigns.sign (phases i j 0) * CanonicalSigns.sign (phases i j 1) *
      CanonicalSigns.sign (phases i j 2))) : ℤ) : ℚ)
  push_cast
  rfl

theorem corrected_evaluation (j : NonpivotMonomial) :
    periodKernelEvaluation (correctedKernelPoint j) =
      column j.val - ((phamCharacterPair j.val).1 • column (0,0,0,0,0) +
        (phamCharacterPair j.val).2 • column (1,0,0,0,0)) := by
  funext i
  apply Int.cast_injective (α := ℚ)
  rw [periodKernelEvaluation_cast]
  change auxiliaryEvaluation i (integralToOfficial (compactifyIntegral (correctedAffineClass j))) = _
  simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply]
  simp only [correctedAffineClass,map_sub,map_add,map_zsmul,auxiliary_intersection,
    zsmul_eq_mul,Int.cast_sub,Int.cast_add,Int.cast_mul]
  rfl

theorem corrected_vanish (j : NonpivotMonomial) :
    planeResidues (periodKernelEvaluation (correctedKernelPoint j)) = 0 := by
  rw [corrected_evaluation,corrected_residues]

end AuxiliarySigns

/-- The image of the integral Griffiths kernel in rational homology equals
the integer span of the 21 plane images. The previous index bound of 27
is sharpened to equality of the lattices. -/
theorem rationalizedPlaneLattice_eq_top : rationalizedPlaneLattice = ⊤ :=
  rationalizedPlaneLattice_eq_top_iff_corrected_residues.mpr AuxiliarySigns.corrected_vanish

end
end OMA.FermatFourfold.Pham
