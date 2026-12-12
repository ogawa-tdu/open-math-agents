import HodgeFermatJoinReweight
import HodgeFermatInfinityAction

/-! # The 32 actual smooth Pham classes in the official affine chart -/

namespace OMA.FermatFourfold.AffineSkeleton

open OMA.HodgeFourCycles OMA.SegreChains OMA.ProjectorCells
open OMA.S_wp_hodge_conjecture OMA.FermatFourfold.Pham Pham.Join

noncomputable section

private abbrev whole := (Set.univ : Set (skeleton 5))

private def toChart : C(whole, lastChart) :=
  (skeletonToChart.comp smoothReweight).comp ⟨Subtype.val,continuous_subtype_val⟩

def fromChart : C(lastChart, whole) :=
  (⟨(Homeomorph.Set.univ _).symm,(Homeomorph.Set.univ _).symm.continuous⟩ : C(skeleton 5,whole)).comp
    ((retract 5).comp ⟨lastChartEquiv,lastChartEquiv.continuous⟩)

private theorem return_toChart (x : whole) : (fromChart (toChart x)).val = smoothReweight x.val := by
  apply Subtype.ext
  change deform 1 (lastChartEquiv (lastChartEquiv.symm (smoothReweight x.val).val)) = _
  rw [lastChartEquiv.apply_symm_apply, deform_fixed (smoothReweight x.val).property]

private def chartHomotopy : (ContinuousMap.id whole).Homotopy (fromChart.comp toChart) where
  toFun p := ⟨smoothReweightHomotopy (p.1,p.2.val),Set.mem_univ _⟩
  continuous_toFun := (smoothReweightHomotopy.continuous.comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  map_zero_left p := Subtype.ext (smoothReweightHomotopy.map_zero_left p.val)
  map_one_left p := Subtype.ext ((smoothReweightHomotopy.map_one_left _).trans (return_toChart p).symm)

def smoothAffineClass : TopCycles →ₗ[ℚ] FourHomology lastChart :=
  (moveFourHomology toChart).comp skeletonClass

theorem return_smoothAffineClass (x : TopCycles) :
    moveFourHomology fromChart (smoothAffineClass x) = skeletonClass x := by
  rw [smoothAffineClass, LinearMap.comp_apply]
  rw [moveFourHomology_comp, ← moveFourHomology_homotopy chartHomotopy, moveFourHomology_id]

private theorem smoothAffine_chain (x : TopCycles) :
    (moveFourCycles toChart (skeletonCycles x)).val = Join.realize x.val := by
  rw [← smoothChartProjection_push]
  change moveChain toChart 4 (∑ a, Finsupp.single (skeletonChamber a) (x.val a)) =
    pushAlong _ _ (∑ a, Finsupp.single (skeletonChamber a) (x.val a))
  rw [map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [moveChain_single_on _ _ (fun _ => Set.mem_univ _), pushAlong_single]
  rfl

/-- The named affine class of each signed chamber is exactly the earlier
smooth translated cycle used in the compactification map. -/
theorem smoothAffineClass_signed (b : BinaryLabel) :
    smoothAffineClass (signedChamber b) = Infinity.affineCycleMap (Pi.single (asTuple b) 1) := by
  classical
  simp only [Infinity.affineCycleMap, LinearMap.sum_apply, LinearMap.smulRight_apply,
    LinearMap.proj_apply, Pi.single_apply, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  change fourCycleClass lastChart (moveFourCycles toChart (skeletonCycles (signedChamber b))) = _
  apply congrArg (fourCycleClass lastChart)
  apply Subtype.ext
  exact (smoothAffine_chain _).trans (realize_signedChamber b)

theorem smoothAffineClass_injective_of_difference (h : fourCycleClass _ differenceCycle ≠ 0) :
    Function.Injective smoothAffineClass := by
  intro x y he
  apply skeletonClass_injective_of_difference h
  simpa only [return_smoothAffineClass] using congrArg (moveFourHomology fromChart) he

private def tupleEquiv : BinaryLabel ≃ Monomial where
  toFun := asTuple
  invFun := Infinity.binaryOf
  left_inv b := by funext i; fin_cases i <;> rfl
  right_inv _ := rfl

private def toBinary : AffineModule ≃ₗ[ℚ] (BinaryLabel → ℚ) :=
  LinearEquiv.funCongrLeft ℚ ℚ tupleEquiv

private theorem toBinary_single (j : Monomial) :
    toBinary (Pi.single j 1) = Pi.single (Infinity.binaryOf j) 1 := by
  classical
  funext b
  change (Pi.single j 1 : AffineModule) (tupleEquiv b) = _
  by_cases e : b = Infinity.binaryOf j
  · subst b
    rw [show tupleEquiv (Infinity.binaryOf j) = j from rfl]
    simp
  · have hn : tupleEquiv b ≠ j := fun h => e (tupleEquiv.eq_symm_apply.mpr h)
    simp [e, hn]

theorem smoothAffine_eq_affineCycleMap :
    (smoothAffineClass.comp signedChamberEquiv.toLinearMap).comp toBinary.toLinearMap =
      Infinity.affineCycleMap := by
  classical
  apply (Pi.basisFun ℚ Monomial).ext
  intro j
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Pi.basisFun_apply]
  rw [toBinary_single, signedChamberEquiv_single, smoothAffineClass_signed]
  rw [show asTuple (Infinity.binaryOf j) = j from rfl]

/-- Retraction reads the signed top cycle of an arbitrary affine Pham combination. -/
theorem retract_affineCycleMap (u : AffineModule) :
    moveFourHomology fromChart (Infinity.affineCycleMap u) =
      skeletonClass (signedChamberEquiv (fun b => u (asTuple b))) := by
  rw [← smoothAffine_eq_affineCycleMap]
  exact return_smoothAffineClass _

theorem affineCycleMap_injective_of_difference (h : fourCycleClass _ differenceCycle ≠ 0) :
    Function.Injective Infinity.affineCycleMap := by
  rw [← smoothAffine_eq_affineCycleMap]
  exact (smoothAffineClass_injective_of_difference h).comp (signedChamberEquiv.injective.comp toBinary.injective)

end
end OMA.FermatFourfold.AffineSkeleton
