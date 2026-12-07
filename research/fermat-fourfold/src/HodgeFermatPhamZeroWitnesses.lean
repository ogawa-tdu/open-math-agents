import HodgeFermatPhamAnchorVertex
import HodgeFermatPhamRowRotation

/-! Finite witnesses for the vanishing factors in the two Pham sign rows. -/
namespace OMA.FermatFourfold.Pham.RowSwap
noncomputable section

def predicted (b : Bool) (i : Fin 21) : ℤ := if b then dsRotatedRow i else dsBaseRow i

private def lastExponent (b : Bool) (j : Fin 6) : Fin 3 :=
  if b = true ∧ j = 5 then 1 else 0

/-- Select one non-anchor coordinate pair. If possible, use an ordinary
exchange away from the rotated coordinate. -/
def selectedPair (b : Bool) (i : Fin 21) : Fin 3 :=
  let o := (yangYuCoordinates i).1
  let e := (yangYuCoordinates i).2
  if e 1 = 0 ∧ o (secondSlot 1) ≠ 5 then 1
  else if e 2 = lastExponent b (o (secondSlot 2)) then 2 else 1

private theorem selected_data (b : Bool) (i : Fin 21) (ha : dsAnchorExponent i ≠ 0)
    (hz : predicted b i = 0) :
    let r := selectedPair b i
    let A := (yangYuPlane i).order (firstSlot r)
    let B := (yangYuPlane i).order (secondSlot r)
    A ≠ 5 ∧ (yangYuCoordinates i).2 r = lastExponent b B ∧
      ∃ s t : Fin 5, A = s.succ ∧ B = t.succ ∧ s ≠ t := by
  revert b i
  decide

/-- In the selected pair the plane phase is precisely the ratio of the
two row-rotation weights. Pulling back the plane gives phase one. -/
theorem selected_phase (b : Bool) (i : Fin 21) (ha : dsAnchorExponent i ≠ 0)
    (hz : predicted b i = 0) :
    let P := yangYuPlane i
    let r := selectedPair b i
    P.phase r * RowRotation.weight b (P.order (firstSlot r)) =
      RowRotation.weight b (P.order (secondSlot r)) := by
  obtain ⟨hA,hE,_⟩ := selected_data b i ha hz
  change cubicRoot ^ ((yangYuCoordinates i).2 (selectedPair b i)).val * _ = _
  rw [hE]
  simp only [RowRotation.weight, hA, and_false, if_false, mul_one]
  unfold lastExponent
  split <;> simp_all

theorem selected_nonanchor (b : Bool) (i : Fin 21) (ha : dsAnchorExponent i ≠ 0)
    (hz : predicted b i = 0) :
    ∃ s t : Fin 5, (yangYuPlane i).order (firstSlot (selectedPair b i)) = s.succ ∧
      (yangYuPlane i).order (secondSlot (selectedPair b i)) = t.succ ∧ s ≠ t :=
  (selected_data b i ha hz).2.2

/-- The thirteen previously unevaluated point intersections in the two rows,
excluding the already evaluated second plane. Columns start at zero. -/
theorem remaining_singleton_zeros (b : Bool) (i : Fin 21) :
    (i ≠ 1 ∧ dsAnchorExponent i ≠ 0 ∧ predicted b i = 0) ↔
      i ∈ (if b then {3,4,5,10,11,14} else {3,5,6,10,14,15,16} : Finset (Fin 21)) := by
  revert b i
  decide

theorem predicted_zero_count :
    ((Finset.univ : Finset (Bool × Fin 21)).filter (fun p => predicted p.1 p.2 = 0)).card = 29 := by
  decide

end
end OMA.FermatFourfold.Pham.RowSwap
