import Mathlib

/-! The similarity objective of MathOverflow 315215, over the complex numbers. -/

namespace JointDiagonalization

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
abbrev BasisChange (n : ℕ) := (Mat n)ˣ

variable {n : ℕ}

def conjugate (V : BasisChange n) (A : Mat n) : Mat n :=
  (V : Mat n) * A * (↑(V⁻¹) : Mat n)

theorem conjugate_mul (V W : BasisChange n) (A : Mat n) :
    conjugate (V * W) A = conjugate V (conjugate W A) := by
  simp [conjugate, mul_assoc]

noncomputable def offEnergy (A : Mat n) : ℝ :=
  ∑ i, ∑ j, if i = j then 0 else ‖A i j‖ ^ 2

/-- The sum of the two off-diagonal Frobenius norms in the original question. -/
noncomputable def loss (V : BasisChange n) (A B : Mat n) : ℝ :=
  Real.sqrt (offEnergy (conjugate V A)) + Real.sqrt (offEnergy (conjugate V B))

def ArbitrarilySmall (A B : Mat n) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ V : BasisChange n, loss V A B < ε

def HasMinimizer (A B : Mat n) : Prop :=
  ∃ V : BasisChange n, ∀ W : BasisChange n, loss V A B ≤ loss W A B

def Upper (A : Mat n) : Prop := ∀ i j, j < i → A i j = 0

def JointlyTriangularizable (A B : Mat n) : Prop :=
  ∃ V : BasisChange n, Upper (conjugate V A) ∧ Upper (conjugate V B)

theorem offEnergy_nonneg (A : Mat n) : 0 ≤ offEnergy A := by
  unfold offEnergy
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro j _
  split <;> positivity

theorem loss_nonneg (V : BasisChange n) (A B : Mat n) : 0 ≤ loss V A B :=
  add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

theorem arbitrarilySmall_iff_isGLB_zero (A B : Mat n) :
    ArbitrarilySmall A B ↔ IsGLB (Set.range (fun V => loss V A B)) 0 := by
  constructor
  · intro h
    constructor
    · rintro _ ⟨V, rfl⟩
      exact loss_nonneg V A B
    · intro b hb
      by_contra! hpos
      obtain ⟨V, hV⟩ := h b hpos
      exact (not_lt_of_ge (hb ⟨V, rfl⟩)) hV
  · intro h ε hε
    by_contra! hall
    have hbound : ε ∈ lowerBounds (Set.range (fun V => loss V A B)) := by
      rintro _ ⟨V, rfl⟩
      exact hall V
    exact (not_lt_of_ge (h.2 hbound)) hε

theorem offEnergy_eq_zero_iff (A : Mat n) :
    offEnergy A = 0 ↔ A.IsDiag := by
  classical
  have hterm (i j : Fin n) : 0 ≤ (if i = j then 0 else ‖A i j‖ ^ 2 : ℝ) := by
    split <;> positivity
  constructor
  · intro h i j hij
    obtain hrows := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => Finset.sum_nonneg (fun j _ => hterm i j))).mp h
    have hentry := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => hterm i j)).mp (hrows i (Finset.mem_univ i)) j (Finset.mem_univ j)
    simpa [hij] using hentry
  · intro h
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    split_ifs with hij
    · rfl
    · simp [h hij]

theorem loss_eq_zero_iff (V : BasisChange n) (A B : Mat n) :
    loss V A B = 0 ↔ (conjugate V A).IsDiag ∧ (conjugate V B).IsDiag := by
  unfold loss
  rw [add_eq_zero_iff_of_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _),
    Real.sqrt_eq_zero (offEnergy_nonneg _), Real.sqrt_eq_zero (offEnergy_nonneg _),
    offEnergy_eq_zero_iff, offEnergy_eq_zero_iff]

theorem commute_of_loss_eq_zero {V : BasisChange n} {A B : Mat n}
    (h : loss V A B = 0) : Commute A B := by
  obtain ⟨hA, hB⟩ := (loss_eq_zero_iff V A B).mp h
  have hprod : conjugate V A * conjugate V B = conjugate V B * conjugate V A := by
    rw [← hA.diagonal_diag, ← hB.diagonal_diag, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    exact mul_comm _ _
  have hcancel := congrArg (conjugate V⁻¹) hprod
  change A * B = B * A
  simpa [conjugate, mul_assoc] using hcancel

theorem not_hasMinimizer_of_arbitrarilySmall_of_not_commute {A B : Mat n}
    (h : ArbitrarilySmall A B) (hn : ¬ Commute A B) : ¬ HasMinimizer A B := by
  rintro ⟨V, hmin⟩
  have hpos : 0 < loss V A B :=
    lt_of_le_of_ne (loss_nonneg V A B) (fun hz => hn (commute_of_loss_eq_zero hz.symm))
  obtain ⟨W, hW⟩ := h _ hpos
  exact (not_lt_of_ge (hmin W)) hW

end JointDiagonalization
