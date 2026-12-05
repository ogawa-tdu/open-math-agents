import SparsePartition.ThreeGeneric

namespace SparsePartition

/-- In three rows, forbid at most one column per row. If no column is
forbidden everywhere, the rows can be assigned to distinct allowed columns. -/
private theorem assign_rows (f : Fin 3 → Option (Fin 3))
    (h : ¬ ∃ j, ∀ i, f i = some j) :
    ∃ a b c : Fin 3, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      f a ≠ some 0 ∧ f b ≠ some 1 ∧ f c ≠ some 2 := by
  let P (g : Fin 3 → Option (Fin 3)) : Prop :=
    (¬ ∃ j, ∀ i, g i = some j) → ∃ a b c : Fin 3, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      g a ≠ some 0 ∧ g b ≠ some 1 ∧ g c ≠ some 2
  have all : ∀ x y z : Option (Fin 3), P ![x,y,z] := by
    dsimp only [P]
    decide
  have eq : ![f 0, f 1, f 2] = f := by funext i; fin_cases i <;> rfl
  exact (eq ▸ all (f 0) (f 1) (f 2) : P f) h

private theorem witness_rows {d : ℕ} (t : Fin 4 → (Fin 3 ↪ Fin d))
    (hover : ∀ ⦃r s⦄, r ≠ s → ∀ ⦃i j⦄, i ∈ Set.range (t r) → i ∈ Set.range (t s) →
      j ∈ Set.range (t r) → j ∈ Set.range (t s) → i = j)
    (hcommon : ¬ ∃ i, ∀ r, i ∈ Set.range (t r)) (r : Fin 4) :
    ∃ a : Fin 3 ↪ Fin 4, ∀ j, t r j ∉ Set.range (t (a j)) := by
  classical
  let f (u : Fin 3) : Option (Fin 3) :=
    if h : ∃ j, t r j ∈ Set.range (t (r.succAbove u)) then some (Classical.choose h) else none
  have iff_mem (u j : Fin 3) : f u = some j ↔ t r j ∈ Set.range (t (r.succAbove u)) := by
    dsimp [f]
    split
    next h =>
      rw [Option.some.injEq]
      constructor
      · rintro rfl; exact Classical.choose_spec h
      · intro hj
        apply (t r).injective
        exact hover (r.succAbove_ne u).symm ⟨_,rfl⟩ (Classical.choose_spec h) ⟨_,rfl⟩ hj
    next h =>
      have hn : t r j ∉ Set.range (t (r.succAbove u)) := fun hj => h ⟨j,hj⟩
      simp [hn]
  have hall : ¬ ∃ j, ∀ u, f u = some j := by
    rintro ⟨j,hj⟩
    apply hcommon
    refine ⟨t r j, fun s => ?_⟩
    rcases Fin.eq_self_or_eq_succAbove r s with rfl | ⟨u,rfl⟩
    · exact ⟨j,rfl⟩
    · exact (iff_mem u j).mp (hj u)
  obtain ⟨a,b,c,hab,hac,hbc,ha,hb,hc⟩ := assign_rows f hall
  let perm : Fin 3 → Fin 3 := ![a,b,c]
  have hp : Function.Injective perm := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [perm, Ne.symm hab, Ne.symm hac, Ne.symm hbc]
  refine ⟨⟨r.succAbove ∘ perm, Fin.succAbove_right_injective.comp hp⟩, ?_⟩
  intro j hj
  have hx := (iff_mem (perm j) j).mpr hj
  fin_cases j <;> simp_all [perm]

/-- For four triples with small pairwise intersections and empty four-way
intersection there is a specialization in which triple r spans the r-th
coordinate hyperplane. The witness uses a different matrix for each family. -/
theorem exists_four_witness {d : ℕ} (t : Fin 4 → (Fin 3 ↪ Fin d))
    (hover : ∀ ⦃r s⦄, r ≠ s → ∀ ⦃i j⦄, i ∈ Set.range (t r) → i ∈ Set.range (t s) →
      j ∈ Set.range (t r) → j ∈ Set.range (t s) → i = j)
    (hcommon : ¬ ∃ i, ∀ r, i ∈ Set.range (t r)) :
    ∃ A : Matrix (Fin 4) (Fin d) ℝ, (∀ r j, A r (t r j) = 0) ∧
      ∀ r, Function.Injective (A.submatrix id (t r)).mulVec := by
  classical
  choose a ha using witness_rows t hover hcommon
  let W : Matrix (Fin 4) (Fin d) (MvPolynomial (Fin 4 × Fin d) ℝ) := fun r i =>
    if i ∈ Set.range (t r) then 0 else MvPolynomial.X (r, i)
  let M (r : Fin 4) := W.submatrix (a r) (t r)
  have witness (r : Fin 4) : ∃ x : Fin 4 × Fin d → ℝ, MvPolynomial.eval x (M r).det ≠ 0 := by
    let x (z : Fin 4 × Fin d) : ℝ :=
      if ∃ k, z.1 = a r k ∧ z.2 = t r k then 1 else 0
    refine ⟨x, ?_⟩
    have hid : (MvPolynomial.eval x).mapMatrix (M r) = 1 := by
      ext i j
      change MvPolynomial.eval x (W (a r i) (t r j)) = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j
      by_cases hij : i = j
      · subst j
        have hx : ∃ k, a r i = a r k ∧ t r i = t r k := ⟨i,rfl,rfl⟩
        simp only [W, if_neg (ha r i), MvPolynomial.eval_X, x, if_pos hx, Matrix.one_apply, if_true]
      · have hx : ¬ ∃ k, a r i = a r k ∧ t r j = t r k := by
          rintro ⟨k,hi,hj⟩
          exact hij (((a r).injective hi).trans ((t r).injective hj).symm)
        by_cases hz : t r j ∈ Set.range (t (a r i))
        · simp only [W, if_pos hz, map_zero, Matrix.one_apply, if_neg hij]
        · simp only [W, if_neg hz, MvPolynomial.eval_X, x, if_neg hx, Matrix.one_apply, if_neg hij]
    rw [RingHom.map_det, hid, Matrix.det_one]
    exact one_ne_zero
  obtain ⟨x,hx⟩ := generic_exists_of_witness (fun r => (M r).det) witness
  let A := W.map (MvPolynomial.eval x)
  refine ⟨A, ?_, ?_⟩
  · intro r j
    change MvPolynomial.eval x (W r (t r j)) = 0
    have hi : t r j ∈ Set.range (t r) := ⟨j,rfl⟩
    simp only [W, if_pos hi, map_zero]
  · intro r p q hpq
    let S := A.submatrix (a r) (t r)
    have hu : IsUnit S.det := by
      apply isUnit_iff_ne_zero.mpr
      have hh := hx r
      rw [RingHom.map_det] at hh
      exact hh
    have he : S.mulVec p = S.mulVec q := by
      funext i
      exact congrFun hpq (a r i)
    have he' := congrArg (S⁻¹).mulVec he
    simpa only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec] using he'

end SparsePartition
