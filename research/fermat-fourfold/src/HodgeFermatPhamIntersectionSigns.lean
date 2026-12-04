import HodgeFermatPlanes
import Mathlib.Data.ZMod.Basic

/-! Numerical specialization of Degtyarev–Shimada, Theorem 2.2, to the 21
Yang–Yu planes. The two rows use the paper's projective chart and orientation.
Comparing them with geometric intersection maps on the supported chain model
requires a separate local intersection proof.
See https://doi.org/10.2969/jmsj/06830975. -/
namespace OMA.FermatFourfold.Pham

/-- For the plane equation z_b = -ζ^e z_a the three values at e = 0,1,2
correspond respectively to -1, exp(-πi/3), exp(πi/3). -/
def dsLocalSign (e : ZMod 3) : ℤ := if e = 2 then 1 else if e = 1 then -1 else 0

/-- For a diagonal translate of the Pham cycle, pull the plane back by the
inverse translate. In an ordered coordinate pair (a,b) this adds t_a-t_b
to the exponent. The ordering sign counts inversions of the six coordinates. -/
def dsTranslatedRow (t : Fin 6 → ZMod 3) (i : Fin 21) : ℤ :=
  let o := (yangYuCoordinates i).1
  let e := (yangYuCoordinates i).2
  let inversions := (Finset.univ : Finset (Fin 6 × Fin 6)).filter
    (fun p => p.1 < p.2 ∧ o p.2 < o p.1)
  (-1 : ℤ)^inversions.card * ∏ k : Fin 3,
    dsLocalSign ((e k).val + t (o (![0,2,4] k)) - t (o (![1,3,5] k)))

def dsBaseRow : Fin 21 → ℤ :=
  ![1,0,-1,0,-1,0,0,0,1,0,0,1,0,-1,0,0,0,0,0,0,0]

def dsRotatedRow : Fin 21 → ℤ :=
  ![-1,0,1,0,0,0,1,0,-1,0,0,0,0,1,0,1,1,0,0,0,0]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem dsBaseRow_eq_formula : dsBaseRow = dsTranslatedRow 0 := by
  funext i
  fin_cases i <;> decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem dsRotatedRow_eq_formula :
    dsRotatedRow = dsTranslatedRow (Pi.single (5 : Fin 6) 1) := by
  funext i
  fin_cases i <;> decide

end OMA.FermatFourfold.Pham
