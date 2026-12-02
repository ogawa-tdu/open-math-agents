import JointDiagonalization.Basic

namespace JointDiagonalization

variable {n : ℕ}

/-- On upper triangular matrices this is conjugation by
`diag(1,t⁻¹,…,t⁻⁽ⁿ⁻¹⁾)` when `t ≠ 0`. Unlike the basis change, the
entrywise polynomial path also has a value at zero. -/
private noncomputable def triangularPath (A : Mat n) (t : ℝ) : Mat n :=
  Matrix.of fun i j => A i j * (t : ℂ) ^ (j.val - i.val)

private noncomputable def triangularScaling (n : ℕ) (t : ℂ) (ht : t ≠ 0) : BasisChange n where
  val := Matrix.diagonal fun i => t⁻¹ ^ i.val
  inv := Matrix.diagonal fun i => t ^ i.val
  val_inv := by simp [Matrix.diagonal_mul_diagonal, ht]
  inv_val := by simp [Matrix.diagonal_mul_diagonal, ht]

private theorem conjugate_scaling {A : Mat n} (hA : Upper A) (t : ℝ) (ht : t ≠ 0) :
    conjugate (triangularScaling n t (Complex.ofReal_ne_zero.mpr ht)) A = triangularPath A t := by
  ext i j
  change (Matrix.diagonal (fun l : Fin n => (t : ℂ)⁻¹ ^ l.val) * A *
      Matrix.diagonal (fun l : Fin n => (t : ℂ) ^ l.val)) i j = _
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  change (t : ℂ)⁻¹ ^ i.val * A i j * (t : ℂ) ^ j.val =
    A i j * (t : ℂ) ^ (j.val - i.val)
  by_cases hij : j < i
  · simp [hA i j hij]
  · have hle : i.val ≤ j.val := Fin.le_iff_val_le_val.mp (le_of_not_gt hij)
    rw [pow_sub₀ _ (Complex.ofReal_ne_zero.mpr ht) hle]
    rw [inv_pow]
    ring

private theorem path_zero_offEnergy {A : Mat n} (hA : Upper A) :
    offEnergy (triangularPath A 0) = 0 := by
  unfold offEnergy
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hp : j.val - i.val ≠ 0 := Nat.sub_ne_zero_of_lt hij
    simp [triangularPath, hp]
  · simp
  · simp [triangularPath, hA i j hji]

private theorem continuous_path_offEnergy (A : Mat n) :
    Continuous (fun t => offEnergy (triangularPath A t)) := by
  unfold offEnergy
  apply continuous_finsetSum
  intro i _
  apply continuous_finsetSum
  intro j _
  by_cases hij : i = j
  · simpa only [hij, if_true] using (continuous_const : Continuous (fun _ : ℝ => (0 : ℝ)))
  · simp only [hij, if_false, triangularPath, Matrix.of_apply]
    fun_prop

/-- Jointly upper triangular matrices have arbitrarily small joint off-diagonal
loss under a common similarity, in every finite dimension. -/
theorem arbitrarilySmall_of_upper {A B : Mat n} (hA : Upper A) (hB : Upper B) :
    ArbitrarilySmall A B := by
  let f (t : ℝ) := Real.sqrt (offEnergy (triangularPath A t)) +
    Real.sqrt (offEnergy (triangularPath B t))
  have hc : Continuous f := (Real.continuous_sqrt.comp (continuous_path_offEnergy A)).add
    (Real.continuous_sqrt.comp (continuous_path_offEnergy B))
  have hzero : f 0 = 0 := by simp [f, path_zero_offEnergy hA, path_zero_offEnergy hB]
  intro ε hε
  obtain ⟨δ, hδ, hclose⟩ := (Metric.continuousAt_iff.mp (hc.continuousAt (x := 0))) ε hε
  have ht : 0 < δ / 2 := by linarith
  have hdist : dist (δ / 2) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht]
    linarith
  have hlt := hclose hdist
  rw [hzero, Real.dist_eq, sub_zero] at hlt
  refine ⟨triangularScaling n (δ / 2 : ℝ) (Complex.ofReal_ne_zero.mpr ht.ne'), ?_⟩
  unfold loss
  rw [conjugate_scaling hA _ ht.ne', conjugate_scaling hB _ ht.ne']
  exact lt_of_le_of_lt (le_abs_self _) hlt

/-- A prior simultaneous triangularization can be composed with the diagonal scaling. -/
theorem arbitrarilySmall_of_jointlyTriangularizable {A B : Mat n}
    (h : JointlyTriangularizable A B) : ArbitrarilySmall A B := by
  obtain ⟨W, hA, hB⟩ := h
  intro ε hε
  obtain ⟨V, hV⟩ := arbitrarilySmall_of_upper hA hB ε hε
  exact ⟨V * W, by simpa only [loss, conjugate_mul] using hV⟩

/-- For a simultaneously triangularizable pair the minimum exists exactly
when some common basis diagonalizes both matrices. -/
theorem hasMinimizer_iff_of_jointlyTriangularizable {A B : Mat n}
    (h : JointlyTriangularizable A B) :
    HasMinimizer A B ↔ ∃ V : BasisChange n,
      (conjugate V A).IsDiag ∧ (conjugate V B).IsDiag := by
  constructor
  · rintro ⟨V, hmin⟩
    refine ⟨V, (loss_eq_zero_iff V A B).mp (le_antisymm ?_ (loss_nonneg V A B))⟩
    by_contra! hpos
    obtain ⟨W, hW⟩ := arbitrarilySmall_of_jointlyTriangularizable h _ hpos
    exact (not_lt_of_ge (hmin W)) hW
  · rintro ⟨V, hV⟩
    refine ⟨V, fun W => ?_⟩
    rw [(loss_eq_zero_iff V A B).mpr hV]
    exact loss_nonneg W A B

end JointDiagonalization
