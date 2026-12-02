import HodgeFermatKoppelmanOffDiagonal

/-! Coordinate expansion of b ∧ (dbar_z b)^3 ∧ h, taking the five holomorphic
source arguments first and the three antiholomorphic target arguments last.
The mixed two-form is written with its target differential before dζ. -/
namespace OMA.FermatFourfold.Pham.KoppelmanOff
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

/-- Positions in the wedge word b,du₁,dζ₁,du₂,dζ₂,du₃,dζ₃,h after sorting
into source rows h,b,dζ₁,dζ₂,dζ₃ followed by target slots du₁,du₂,du₃. -/
private def slotOrder : Fin 8 → Fin 8 := ![7,0,2,4,6,1,3,5]

private def crossings : ℕ :=
  ∑ i : Fin 8, (Finset.univ.filter (fun j : Fin 8 => i < j ∧ slotOrder j < slotOrder i)).card

private theorem crossings_eq : crossings = 13 := by decide

/-- The two Leibniz alternations of the mixed wedge on coordinate source
vectors and arbitrary target arguments, with D i the Leray derivative along
the i-th target argument. No factorial is included in the exterior product. -/
def mixedWedgeCoefficient (h b : Row) (D : Fin 3 → Row) : ℂ :=
  (-1 : ℂ)^crossings * ∑ τ : Equiv.Perm (Fin 3), Equiv.Perm.sign τ •
    ∑ σ : Equiv.Perm (Fin 5), Equiv.Perm.sign σ • ∏ i,
      (Matrix.vecCons h (Matrix.vecCons b (D ∘ τ))) (σ i) i

theorem mixedWedgeCoefficient_eq (h b : Row) (D : Fin 3 → Row) :
    mixedWedgeCoefficient h b D = -6 * (numerator h b) D := by
  have hsource (τ : Equiv.Perm (Fin 3)) :
      (∑ σ : Equiv.Perm (Fin 5), Equiv.Perm.sign σ • ∏ i,
        (Matrix.vecCons h (Matrix.vecCons b (D ∘ τ))) (σ i) i) = (numerator h b) (D ∘ τ) :=
    (Matrix.det_apply (Matrix.vecCons h (Matrix.vecCons b (D ∘ τ)))).symm
  have htarget (τ : Equiv.Perm (Fin 3)) :
      Equiv.Perm.sign τ • (numerator h b) (D ∘ τ) = (numerator h b) D :=
    ((numerator h b).toAlternatingMap.map_congr_perm D τ).symm
  simp only [mixedWedgeCoefficient, crossings_eq, hsource, htarget, Finset.sum_const,
    Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  norm_num [Nat.factorial, nsmul_eq_mul]

/-- The top-input mixed wedge coefficient of the projective formula. -/
def polarizedWedge (k : Fin 6) (w z : Homogeneous) (t : Homogeneous)
    (v : Fin 3 → Homogeneous) : ℂ :=
  mixedWedgeCoefficient (affineRow k (Hefer.Projective.weightedHefer w z)) (lerayRow k w z t)
    (fun i => fderiv ℂ (lerayRow k w z) t (v i))

theorem polarizedWedge_eq (k : Fin 6) (w z t : Homogeneous) (v : Fin 3 → Homogeneous) :
    polarizedWedge k w z t v = -6 * polarizedKernel k w z t v :=
  mixedWedgeCoefficient_eq _ _ _

end
end OMA.FermatFourfold.Pham.KoppelmanOff
