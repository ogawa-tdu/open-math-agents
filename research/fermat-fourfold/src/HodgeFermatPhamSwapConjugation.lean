import HodgeFermatPhamSwapPlane
import HodgeFermatPhamRowRotation
import HodgeFermatPhamRowSwap

/-! A phase-corrected plane symmetry acts on a rotated Pham row by
conjugating an ordinary transposition on the base row. -/
namespace OMA.FermatFourfold.Pham.RowSwap
open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles
open RowRotation
noncomputable section

private theorem conjugate_vector (b : Bool) (P : PlaneData) (r : Fin 3)
    (h : P.phase r * weight b (P.order (firstSlot r)) = weight b (P.order (secondSlot r)))
    (v : Fin 6 → ℂ) :
    SwapPlane.swapVector P r (fun j => weight b j * v j) =
      fun j => weight b j * v (Equiv.swap (P.order (firstSlot r)) (P.order (secondSlot r)) j) := by
  have ne : P.order (firstSlot r) ≠ P.order (secondSlot r) := by
    apply P.order.injective.ne
    exact (show ∀ k : Fin 3, firstSlot k ≠ secondSlot k by decide) r
  have hα : P.phase r ≠ 0 := by
    intro e
    simpa [e] using P.cube_one r
  funext j
  by_cases hA : j = P.order (firstSlot r)
  · subst j
    simp only [SwapPlane.swapVector, if_true, Equiv.swap_apply_left, ← h,
      mul_assoc, inv_mul_cancel_left₀ hα]
  by_cases hB : j = P.order (secondSlot r)
  · subst j
    simp only [SwapPlane.swapVector, if_false, ne.symm, if_true, Equiv.swap_apply_right]
    rw [← mul_assoc, h]
  · simp [SwapPlane.swapVector, Equiv.swap_apply_def, hA, hB]

/-- Rotating after exchanging the base-row axes equals applying the
plane-preserving exchange to the rotated point. -/
theorem rotation_intertwines (b : Bool) (P : PlaneData) (r : Fin 3)
    (h : P.phase r * weight b (P.order (firstSlot r)) = weight b (P.order (secondSlot r))) :
    (SwapPlane.onCubic P r).comp (rotate b) =
      (rotate b).comp (permute (Equiv.swap (P.order (firstSlot r)) (P.order (secondSlot r)))) := by
  let τ := Equiv.swap (P.order (firstSlot r)) (P.order (secondSlot r))
  ext x : 1
  apply Subtype.ext
  obtain ⟨v,hv,he,_⟩ := x.property
  have hw : (fun j => weight b j * v j) ≠ 0 := by
    intro e
    apply hv
    funext j
    exact (mul_eq_zero.mp (congrFun e j)).resolve_left (weight_ne b j)
  have hp : (fun j => v (τ j)) ≠ 0 := by
    intro e
    apply hv
    funext j
    simpa using congrFun e (τ.symm j)
  exact (SwapPlane.onCubic_rep P r (rotate b x) hw (rotate_rep b x hv he).symm).trans
    ((congrArg projPt (conjugate_vector b P r h v)).trans
      (rotate_rep b (permute τ x) hp (permute_rep τ x he).symm).symm)

end
end OMA.FermatFourfold.Pham.RowSwap
