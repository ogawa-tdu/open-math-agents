import HodgeFermatPhamAuxiliarySlots

/-! On each of the 32 independent affine generators the residue of the
auxiliary intersection vector factors through the two period coordinates.
The underlying vector is identified with geometric intersections separately. -/
namespace OMA.FermatFourfold.Pham.AuxiliarySigns

private def factor (a : Fin 3) : ℤ := if a = 2 then 1 else if a = 1 then -1 else 0

/-- Read a column of the 21 by 32 matrix. One minus sign comes from
complementing the five chamber choices when undoing the chart. -/
def column (j : Monomial) (i : Fin 21) : ℤ :=
  let e := phases i j
  Neg.neg ((-1 : ℤ) ^ (swaps i).length * (factor (e 0) * factor (e 1) * factor (e 2)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem column_residues (j : Monomial) :
    planeResidues (column j) =
      (((8 * (phamCharacterPair j).1 + 2 * (phamCharacterPair j).2 : ℤ) : ZMod 9),
       ((phamCharacterPair j).2 : ZMod 3)) := by
  obtain ⟨a,b,c,d,e⟩ := j
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> fin_cases e <;> decide

/-- Subtracting the two pivot columns according to the period character
therefore kills both obstructions simultaneously. -/
theorem corrected_residues (j : Monomial) :
    planeResidues (column j -
      ((phamCharacterPair j).1 • column (0,0,0,0,0) +
       (phamCharacterPair j).2 • column (1,0,0,0,0))) = 0 := by
  have h₀ : phamCharacterPair (0,0,0,0,0) = (1,0) := by decide
  have h₁ : phamCharacterPair (1,0,0,0,0) = (0,1) := by decide
  rw [map_sub,map_add,map_smul,map_smul,column_residues,column_residues,column_residues,h₀,h₁]
  apply Prod.ext <;> simp [zsmul_eq_mul]
  ring

end OMA.FermatFourfold.Pham.AuxiliarySigns
