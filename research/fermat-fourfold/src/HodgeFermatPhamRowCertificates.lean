import HodgeFermatPhamCovariance
import HodgeFermatPhamZeroWitnesses

/-! Finite coordinate certificates for the nonzero Pham–Yang–Yu entries.
All indices start at zero. The permutation is supplied as a word in
transpositions of the five non-anchor coordinates. Its action, the phases
in all six slots, and the parity are checked independently in Lean. -/
namespace OMA.FermatFourfold.Pham.RowTransport
open RowSwap Covariance

abbrev Word := List (Fin 5 × Fin 5)

def wordPerm : Word → Equiv.Perm (Fin 6)
  | [] => Equiv.refl _
  | (a,b) :: tail => (Equiv.swap a.succ b.succ).trans (wordPerm tail)

/-- At anchor phase 2, compare directly with plane 0. At phase 1,
the first and second rotations reduce to planes 20 and 0 respectively. -/
def refIndex (m : Fin 3) : Fin 21 := if m = 1 then 20 else 0

def word : Bool → Fin 21 → Fin 3 → Word
  | false, 2, 0 => [(3,4),(2,4),(1,3)]
  | false, 4, 0 => [(3,4),(2,4),(0,4)]
  | false, 8, 1 => [(0,2)]
  | false, 8, 2 => [(2,3),(1,3),(0,1)]
  | false, 11, 0 => [(3,4),(2,3),(1,4),(0,3)]
  | false, 13, 0 => [(1,3)]
  | true, 0, 0 => [(1,4)]
  | true, 2, 0 => [(3,4),(2,4),(1,3),(0,4)]
  | true, 6, 1 => [(2,3),(1,2),(0,2)]
  | true, 6, 2 => [(2,3)]
  | true, 8, 1 => [(3,4),(0,2)]
  | true, 8, 2 => [(3,4),(2,4),(1,4),(0,1)]
  | true, 13, 0 => [(3,4),(1,4)]
  | true, 15, 1 => [(0,1)]
  | true, 15, 2 => [(1,3)]
  | true, 16, 0 => [(3,4),(2,4),(1,2),(0,1)]
  | _, _, _ => []

def slot (i : Fin 21) (j : Fin 6) := (yangYuCoordinates i).1 j

def block : Fin 6 → Fin 3 := ![0,0,1,1,2,2]

def phaseExp (i : Fin 21) (j : Fin 6) : ℕ :=
  if j.val % 2 = 0 then ((yangYuCoordinates i).2 (block j)).val else 0

def axisExp (i : Fin 21) (m : Fin 3) (j : Fin 6) : ℕ :=
  if j = (dsAnchorIndex i).succ then m.val else 0

def rowExp (b : Bool) (j : Fin 6) : ℕ := if b = true ∧ j = 5 then 1 else 0

def totalExp (b : Bool) (i : Fin 21) (m : Fin 3) (j : Fin 6) : ℕ :=
  phaseExp i j + (rowExp b (slot i j) + axisExp i m (slot i j))

/-- Exchange the two slots in a non-anchor pair when the pulled-back
exponent there is 1. This normalizes it to exponent 2. -/
def flips (b : Bool) (i : Fin 21) (r : Fin 3) : Bool :=
  decide (r ≠ 0 ∧ ((((yangYuCoordinates i).2 r).val + 3 -
    rowExp b (slot i (secondSlot r))) % 3 = 1))

def offset (b : Bool) (i : Fin 21) (m : Fin 3) (r : Fin 3) : ℕ :=
  totalExp b i m (if flips b i r then firstSlot r else secondSlot r)

abbrev Needed (b : Bool) (i : Fin 21) (m : Fin 3) : Prop :=
  predicted b i ≠ 0 ∧ ((dsAnchorExponent i = 2 ∧ m = 0) ∨ (dsAnchorExponent i = 1 ∧ m ≠ 0))

theorem anchor_cases (b : Bool) (i : Fin 21) (h : predicted b i ≠ 0) :
    dsAnchorExponent i = 2 ∨ dsAnchorExponent i = 1 := by
  revert b i
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem word_data (b : Bool) (i : Fin 21) (m : Fin 3) (h : Needed b i m) :
    (∀ p ∈ word b i m, p.1 ≠ p.2) ∧
    (m = 1 ∨ predicted b i = (if m = 2 then -1 else 1) * (-1 : ℤ) ^ (word b i m).length) := by
  revert b i m
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem slot_data (b : Bool) (i : Fin 21) (m : Fin 3) (h : Needed b i m) (j : Fin 6) :
    let k := withinPair (flips b i) j
    slot i j = wordPerm (word b i m) (slot (refIndex m) k) ∧
    totalExp b i m j % 3 = (offset b i m (block j) + phaseExp (refIndex m) k) % 3 := by
  revert b i m h j
  decide

end OMA.FermatFourfold.Pham.RowTransport
