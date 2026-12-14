import HodgeFermatPhamRowCertificates
import HodgeFermatPlaneLatticeCongruences

/-! Coordinate certificates for the 21 auxiliary planes in the original
affine chart. The anchor is the last homogeneous coordinate. We move its
pair to the front and reverse that pair to put the anchor first. -/
namespace OMA.FermatFourfold.Pham.AuxiliarySigns
open RowTransport

def slot (i : Fin 21) := (auxiliaryCoordinates i).1

private def reorder (i : Fin 21) : Fin 6 → Fin 6 :=
  if slot i 1 = 5 then ![1,0,2,3,4,5]
  else if slot i 3 = 5 then ![2,3,1,0,4,5]
  else ![4,5,2,3,1,0]

def old (i : Fin 21) : Fin 6 → Fin 6 :=
  if slot i 1 = 5 then ![1,0,2,3,4,5]
  else if slot i 3 = 5 then ![3,2,0,1,4,5]
  else ![5,4,2,3,0,1]

def pairs (i : Fin 21) : Equiv.Perm (Fin 6) :=
  ⟨reorder i,old i,by intro k; revert i k; decide,by intro k; revert i k; decide⟩

theorem paired (i : Fin 21) (r : Fin 3) : ∃ s : Fin 3,
    (pairs i (firstSlot r) = firstSlot s ∧ pairs i (secondSlot r) = secondSlot s) ∨
    (pairs i (firstSlot r) = secondSlot s ∧ pairs i (secondSlot r) = firstSlot s) := by
  revert i r
  decide

def swaps : Fin 21 → Word
  | 0 | 1 | 2 => [(3,4),(2,3),(1,2),(0,2)]
  | 3 | 4 => [(2,4),(1,2),(0,2)]
  | 5 => [(2,3),(1,3)]
  | 6 => [(3,4),(2,3),(0,1)]
  | 7 => [(2,4),(0,1)]
  | 8 => [(2,3),(1,2)]
  | 9 | 10 => [(0,1)]
  | 11 | 12 => [(3,4),(2,4),(1,2)]
  | 13 | 14 | 15 | 16 => [(1,3),(0,1)]
  | 17 => [(2,3),(1,2),(0,1)]
  | _ => [(3,4),(2,4),(1,2),(0,1)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem slot_certificate (i : Fin 21) :
    (∀ p ∈ swaps i, p.1 ≠ p.2) ∧
    ∀ k, (![1,2,3,4,5,0] : Fin 6 → Fin 6) (slot i k) =
      wordPerm (swaps i) ((yangYuCoordinates 0).1 (pairs i k)) := by
  revert i
  decide

def auxExp (i : Fin 21) (k : Fin 6) : ℕ :=
  if k.val % 2 = 0 then ((auxiliaryCoordinates i).2 (block k)).val else 0

/-- Plane normalization plus affine translation and undoing the ordered chart. -/
def total (i : Fin 21) (j : Monomial) (k : Fin 6) : ℕ :=
  auxExp i k + (binaryExponent j (slot i k) + (if slot i k = 5 then 0 else 2))

/-- The exponent on the trailing slot can be divided out of both slots. -/
def trailing (i : Fin 21) (j : Monomial) (r : Fin 3) : ℕ :=
  total i j (old i (secondSlot r))

def phases (i : Fin 21) (j : Monomial) (r : Fin 3) : Fin 3 :=
  ⟨(total i j (old i (firstSlot r)) + 3 - trailing i j r % 3) % 3, Nat.mod_lt _ (by decide)⟩

def weightExp (i : Fin 21) (j : Monomial) (r : Fin 3) : ℕ :=
  trailing i j (block (pairs i (firstSlot r)))

def canonicalExp (e : Fin 3 → Fin 3) (k : Fin 6) : ℕ :=
  if k.val % 2 = 0 then (e (block k)).val else 0

private theorem weight_slot (i : Fin 21) (k : Fin 6) :
    block (pairs i (firstSlot (block k))) = block (pairs i k) := by
  revert i k
  decide

theorem exp_certificate (i : Fin 21) (j : Monomial) (k : Fin 6) :
    total i j k % 3 =
    (weightExp i j (block k) + canonicalExp (phases i j) (pairs i k)) % 3 := by
  have h (s : Fin 6) : total i j (old i s) % 3 =
      (trailing i j (block s) + canonicalExp (phases i j) s) % 3 := by
    have hp (r : Fin 3) : total i j (old i (firstSlot r)) % 3 =
        (trailing i j r + (phases i j r).val) % 3 := by
      unfold phases
      dsimp only
      omega
    fin_cases s
    · exact hp 0
    · rfl
    · exact hp 1
    · rfl
    · exact hp 2
    · rfl
  rw [weightExp,weight_slot]
  have he : old i (pairs i k) = k := (pairs i).symm_apply_apply k
  simpa only [he] using h (pairs i k)

end OMA.FermatFourfold.Pham.AuxiliarySigns
