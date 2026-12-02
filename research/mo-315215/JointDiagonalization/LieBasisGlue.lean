import Mathlib

namespace JointDiagonalization

open Module

/-- Put a common invariant line first, then lift the ordered basis of the quotient. -/
theorem exists_lie_upper_basis_of_line_quotient {L V : Type*} [LieRing L] [LieAlgebra ℂ L]
    [AddCommGroup V] [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V]
    (W : LieSubmodule ℂ L V) (bW : Basis (Fin 1) ℂ W) {k : ℕ}
    (bQ : Basis (Fin k) ℂ (V ⧸ W))
    (hq : ∀ (x : L) (i j : Fin k), j < i → bQ.repr ⁅x, bQ j⁆ i = 0) :
    ∃ b : Basis (Fin (k+1)) ℂ V, ∀ (x : L) (i j : Fin (k+1)),
      j < i → b.repr ⁅x, b j⁆ i = 0 := by
  classical
  let e : Fin (k+1) ≃ Fin 1 ⊕ Fin k :=
    { toFun := Fin.cases (.inl 0) (.inr ·)
      invFun := Sum.elim (fun _ => 0) Fin.succ
      left_inv := Fin.cases rfl (fun _ => rfl)
      right_inv := by
        rintro (i | j)
        · fin_cases i; rfl
        · rfl }
  let b := bW.sumQuot bQ
  refine ⟨b.reindex e.symm, ?_⟩
  intro x i j hij
  simp only [Basis.repr_reindex_apply, Basis.reindex_apply, Equiv.symm_symm]
  cases i using Fin.cases with
  | zero => exact (Fin.not_lt_zero _ hij).elim
  | succ i =>
    cases j using Fin.cases with
    | zero =>
      change b.repr ⁅x, b (Sum.inl 0)⁆ (Sum.inr i) = 0
      rw [show b (Sum.inl 0) = (bW 0 : V) from bW.sumQuot_inl bQ 0]
      exact bW.sumQuot_repr_inr_of_mem bQ _ (W.lie_mem (bW 0).property) i
    | succ j =>
      change b.repr ⁅x, b (Sum.inr j)⁆ (Sum.inr i) = 0
      rw [Basis.sumQuot_repr_inr]
      change bQ.repr ⁅x, Submodule.Quotient.mk (b (Sum.inr j))⁆ i = 0
      rw [Basis.sumQuot_inr]
      exact hq x i j (Fin.succ_lt_succ_iff.mp hij)

end JointDiagonalization
