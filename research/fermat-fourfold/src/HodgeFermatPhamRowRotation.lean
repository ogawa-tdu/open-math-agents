import HodgeFermatInfinityAction
import HodgeFermatPhamPositiveVertex

/-! The two ordered Pham cycles differ by the cubic rotation of the last homogeneous coordinate. -/
namespace OMA.FermatFourfold.Pham.RowRotation
open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles OMA.SegreChains
open OMA.ProjectorCells
noncomputable section

def weight (b : Bool) (j : Fin 6) : ℂ := if b = true ∧ j = 5 then cubicRoot else 1

theorem weight_cube (b : Bool) (j : Fin 6) : weight b j ^ 3 = 1 := by
  unfold weight
  split <;> simp [primitive_cubicRoot.pow_eq_one]

theorem weight_ne (b : Bool) (j : Fin 6) : weight b j ≠ 0 := by
  intro h
  simpa [h] using weight_cube b j

/-- Squaring the deck transformation multiplies the first five coordinates
by ζ²; projective rescaling by ζ leaves only the last coordinate rotated. -/
def rotate (b : Bool) : C(cubic,cubic) :=
  if b then Infinity.deck.comp Infinity.deck else ContinuousMap.id _

theorem rotate_rep (b : Bool) (x : cubic) {v : Fin 6 → ℂ} (_hv : v ≠ 0) (he : projPt v = x.val) :
    (rotate b x).val = projPt (fun j => weight b j * v j) := by
  cases b
  · simpa [rotate,weight] using he.symm
  · change translate Infinity.diagonal (translate Infinity.diagonal x.val) = _
    rw [← he,translate_rep,translate_rep]
    have hn : cubicRoot ≠ 0 := weight_ne true 5
    rw [← projector_scale cubicRoot hn (scaled Infinity.diagonal (scaled Infinity.diagonal v))]
    apply congrArg projPt
    funext j
    have cube := primitive_cubicRoot.pow_eq_one
    fin_cases j <;> simp [scaled,weight,unitWeight,binaryExponent,Infinity.diagonal,Pi.smul_apply] <;>
      linear_combination (v _) * cube

@[simp] theorem rotate_false : rotate false = ContinuousMap.id cubic := rfl

theorem rotate_three (b : Bool) (x : cubic) : rotate b (rotate b (rotate b x)) = x := by
  cases b
  · rfl
  · change Infinity.deck (Infinity.deck (Infinity.deck (Infinity.deck (Infinity.deck (Infinity.deck x))))) = x
    rw [Infinity.deck_three,Infinity.deck_three]

theorem rotate_chamber (b : Bool) (s : Finset (Fin 5)) :
    imageSimplexOn (rotate b) (dsOrderedChamber false s) (positiveChamber_mem_cubic s) =
      dsOrderedChamber b s := by
  ext t : 1
  let x : cubic := ⟨dsOrderedChamber false s t,positiveChamber_mem_cubic s t⟩
  have hv : positiveVector s t ≠ 0 := fun e => one_ne_zero (congrFun e 0)
  change (rotate b x).val = _
  rw [rotate_rep b x hv (dsOrderedChamber_false_rep s t).symm,dsOrderedChamber_rep]
  apply congrArg projPt
  funext k
  cases k using Fin.cases with
  | zero => simp [weight,positiveVector]
  | succ j => simp [weight,positiveVector,positivePhase,mul_assoc]

theorem orderedCycle (b : Bool) : moveFourCycles (rotate b) (dsOrderedCycle false) = dsOrderedCycle b := by
  apply Subtype.ext
  change moveChain (rotate b) 4 (dsOrderedCycle false).val = (dsOrderedCycle b).val
  rw [dsOrderedCycle_chain,dsOrderedCycle_chain,map_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [moveChain_single_on _ _ (positiveChamber_mem_cubic s),rotate_chamber]

/-- Transport of the oriented class on the official singular four-homology. -/
theorem orderedClass (b : Bool) :
    moveFourHomology (rotate b) (dsOrderedClass false) = dsOrderedClass b := by
  change fourCycleClass cubic (moveFourCycles _ _) = _
  rw [orderedCycle]
  rfl

end
end OMA.FermatFourfold.Pham.RowRotation
