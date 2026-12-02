import JointDiagonalization.Basic

/-! Solvability of the matrices whose simultaneous conjugates have diagonal limits. -/

namespace JointDiagonalization

open Filter LieAlgebra
open scoped Topology

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ}

private theorem conjugate_add' (V : BasisChange n) (M N : Mat n) :
    conjugate V (M + N) = conjugate V M + conjugate V N := by
  simp [conjugate, add_mul, mul_add]

private theorem conjugate_smul' (V : BasisChange n) (c : ℂ) (M : Mat n) :
    conjugate V (c • M) = c • conjugate V M := by
  simp [conjugate]

private theorem conjugate_bracket (V : BasisChange n) (M N : Mat n) :
    conjugate V ⁅M,N⁆ = ⁅conjugate V M, conjugate V N⁆ := by
  simp [conjugate, Ring.lie_def, mul_sub, sub_mul, mul_assoc]

private theorem tendsto_bracket_zero {V : ℕ → BasisChange n} {M N D E : Mat n}
    (hD : D.IsDiag) (hE : E.IsDiag)
    (hM : Tendsto (fun k => conjugate (V k) M) atTop (𝓝 D))
    (hN : Tendsto (fun k => conjugate (V k) N) atTop (𝓝 E)) :
    Tendsto (fun k => conjugate (V k) ⁅M,N⁆) atTop (𝓝 0) := by
  have hDE : D * E = E * D := by
    rw [← hD.diagonal_diag, ← hE.diagonal_diag, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    exact mul_comm _ _
  simp_rw [conjugate_bracket]
  simpa only [Ring.lie_def, hDE, sub_self] using
    (hM.mul hN).sub (hN.mul hM)

private def diagonalLimitAlgebra (V : ℕ → BasisChange n) : LieSubalgebra ℂ (Mat n) where
  carrier := {M | ∃ D : Mat n, D.IsDiag ∧ Tendsto (fun k => conjugate (V k) M) atTop (𝓝 D)}
  zero_mem' := ⟨0, Matrix.isDiag_zero, by simpa only [conjugate, mul_zero, zero_mul] using
    (tendsto_const_nhds (x := (0 : Mat n)) (f := atTop (α := ℕ)))⟩
  add_mem' := by
    rintro M N ⟨D,hD,hM⟩ ⟨E,hE,hN⟩
    exact ⟨D+E, hD.add hE, by simpa only [conjugate_add'] using hM.add hN⟩
  smul_mem' := by
    rintro c M ⟨D,hD,hM⟩
    exact ⟨c • D, hD.smul c, by simpa only [conjugate_smul'] using hM.const_smul c⟩
  lie_mem' := by
    rintro M N ⟨D,hD,hM⟩ ⟨E,hE,hN⟩
    exact ⟨0, Matrix.isDiag_zero, tendsto_bracket_zero hD hE hM hN⟩

private def vanishingSubmodule (V : ℕ → BasisChange n) : Submodule ℂ (diagonalLimitAlgebra V) where
  carrier := {M | Tendsto (fun k => conjugate (V k) M.val) atTop (𝓝 0)}
  zero_mem' := by simp [conjugate]
  add_mem' := by
    intro M N hM hN
    change Tendsto (fun k => conjugate (V k) M.val) atTop (𝓝 0) at hM
    change Tendsto (fun k => conjugate (V k) N.val) atTop (𝓝 0) at hN
    change Tendsto (fun k => conjugate (V k) (M.val + N.val)) _ _
    simpa only [conjugate_add', add_zero] using hM.add hN
  smul_mem' := by
    intro c M hM
    change Tendsto (fun k => conjugate (V k) M.val) atTop (𝓝 0) at hM
    change Tendsto (fun k => conjugate (V k) (c • M.val)) _ _
    simpa only [conjugate_smul', smul_zero] using hM.const_smul c

/-- A matrix similar to a sequence converging to zero has only the eigenvalue zero. -/
private theorem nilpotent_of_conjugates_tendsto_zero {V : ℕ → BasisChange n} {M : Mat n}
    (h : Tendsto (fun k => conjugate (V k) M) atTop (𝓝 0)) : IsNilpotent M := by
  have hc (k : ℕ) : (conjugate (V k) M).charpoly = M.charpoly := by
    unfold conjugate
    rw [Matrix.charpoly_mul_comm, ← mul_assoc]
    simp
  have hpoly : M.charpoly = (0 : Mat n).charpoly := by
    apply Polynomial.funext
    intro t
    have hdet : Continuous (fun X : Mat n => (Matrix.scalar (Fin n) t - X).det) := by fun_prop
    have ht := (hdet.tendsto (0 : Mat n)).comp h
    have he (k : ℕ) : (Matrix.scalar (Fin n) t - conjugate (V k) M).det = M.charpoly.eval t := by
      rw [← Matrix.eval_charpoly, hc]
    have hconst : Tendsto (fun _ : ℕ => M.charpoly.eval t) atTop (𝓝 ((0 : Mat n).charpoly.eval t)) := by
      simpa only [Function.comp_def, Matrix.eval_charpoly (0 : Mat n), he] using ht
    exact tendsto_nhds_unique tendsto_const_nhds hconst
  have hnil := M.aeval_self_charpoly
  rw [hpoly] at hnil
  exact ⟨n, by simpa using hnil⟩

/-- The Lie algebra of all matrices with diagonal limits has nilpotent derived algebra. -/
private theorem diagonalLimit_solvable (V : ℕ → BasisChange n) :
    IsSolvable (diagonalLimitAlgebra V) := by
  let L := diagonalLimitAlgebra V
  let I := derivedSeries ℂ L 1
  have hder : I.toLieSubalgebra.toSubmodule ≤ vanishingSubmodule V := by
    rw [show I.toLieSubalgebra.toSubmodule =
        Submodule.span ℂ {⁅x,y⁆ | (x : L) (y : L)} from coe_derivedSeries_one_eq ℂ L]
    apply Submodule.span_le.mpr
    rintro z ⟨x,y,rfl⟩
    obtain ⟨D,hD,hx⟩ := x.property
    obtain ⟨E,hE,hy⟩ := y.property
    exact tendsto_bracket_zero hD hE hx hy
  have : LieRing.IsNilpotent I := by
    apply (LieAlgebra.isNilpotent_iff_forall (R := ℂ)).mpr
    intro x
    apply I.toLieSubalgebra.isNilpotent_ad_of_isNilpotent_ad
    apply L.isNilpotent_ad_of_isNilpotent_ad
    apply LieAlgebra.ad_nilpotent_of_nilpotent
    exact nilpotent_of_conjugates_tendsto_zero (V := V) (hder x.property)
  obtain ⟨k,hk⟩ := IsSolvable.solvable ℂ I
  apply IsSolvable.mk (R := ℂ) (k := k+1)
  change derivedSeriesOfIdeal ℂ L (k+1) ⊤ = ⊥
  rw [derivedSeriesOfIdeal_add]
  exact (LieIdeal.derivedSeries_eq_bot_iff I k).mp hk

/-- Matrices with simultaneous diagonal limits lie in a common solvable complex Lie algebra. -/
theorem exists_solvable_of_diagonal_limit {A B X Y : Mat n} (V : ℕ → BasisChange n)
    (hX : X.IsDiag) (hY : Y.IsDiag)
    (hA : Tendsto (fun k => conjugate (V k) A) atTop (𝓝 X))
    (hB : Tendsto (fun k => conjugate (V k) B) atTop (𝓝 Y)) :
    ∃ L : LieSubalgebra ℂ (Mat n), IsSolvable L ∧ A ∈ L ∧ B ∈ L :=
  ⟨diagonalLimitAlgebra V, diagonalLimit_solvable V, ⟨X,hX,hA⟩, ⟨Y,hY,hB⟩⟩

end JointDiagonalization
