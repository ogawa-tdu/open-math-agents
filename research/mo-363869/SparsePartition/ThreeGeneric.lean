import Mathlib

namespace SparsePartition

/-- A finite collection of nonzero real polynomials is simultaneously nonzero somewhere. -/
theorem generic_exists {σ ι : Type*} [Fintype ι] (p : ι → MvPolynomial σ ℝ)
    (hp : ∀ i, p i ≠ 0) :
    ∃ x : σ → ℝ, ∀ i, MvPolynomial.eval x (p i) ≠ 0 := by
  classical
  have hprod : ∏ i, p i ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => hp i
  have hex : ∃ x : σ → ℝ, MvPolynomial.eval x (∏ i, p i) ≠ 0 := by
    by_contra! hall
    apply hprod
    apply MvPolynomial.funext
    intro x
    simpa only [map_zero] using hall x
  obtain ⟨x, hx⟩ := hex
  rw [map_prod] at hx
  exact ⟨x, fun i => Finset.prod_ne_zero_iff.mp hx i (Finset.mem_univ i)⟩

/-- The individual nonvanishing witnesses may be different for each polynomial. -/
theorem generic_exists_of_witness {σ ι : Type*} [Fintype ι] (p : ι → MvPolynomial σ ℝ)
    (hp : ∀ i, ∃ x : σ → ℝ, MvPolynomial.eval x (p i) ≠ 0) :
    ∃ x : σ → ℝ, ∀ i, MvPolynomial.eval x (p i) ≠ 0 := by
  apply generic_exists
  intro i heq
  obtain ⟨x, hx⟩ := hp i
  exact hx (by simp [heq])

/-- Matrix with one independent polynomial indeterminate at each position. -/
noncomputable def genericEntries (d : ℕ) (m : ℕ := 4) :
    Matrix (Fin m) (Fin d) (MvPolynomial (Fin m × Fin d) ℝ) :=
  fun r i => MvPolynomial.X (r, i)

private noncomputable def rowMinor {m d : ℕ} (e : Fin m ↪ Fin d) :
    MvPolynomial (Fin m × Fin d) ℝ :=
  ((genericEntries d m).submatrix id e).det

private theorem eval_rowMinor {m d : ℕ} (x : Fin m × Fin d → ℝ) (e : Fin m ↪ Fin d) :
    MvPolynomial.eval x (rowMinor e) = (Matrix.of fun r c : Fin m => x (r, e c)).det := by
  rw [rowMinor, RingHom.map_det]
  apply congrArg Matrix.det
  ext r c
  change MvPolynomial.eval x (MvPolynomial.X (r, e c)) = _
  exact MvPolynomial.eval_X _

/-- A full-spark real matrix can meet any finite family of polynomial
nonvanishing constraints, provided every constraint can be satisfied on its own. -/
theorem exists_full_spark_with_rows {m d : ℕ} {ι : Type*} [Fintype ι]
    (p : ι → MvPolynomial (Fin m × Fin d) ℝ)
    (hp : ∀ i, ∃ a, MvPolynomial.eval a (p i) ≠ 0) :
    ∃ A : Matrix (Fin m) (Fin d) ℝ,
      (∀ e : Fin m ↪ Fin d, Function.Injective (A.submatrix id e).mulVec) ∧
      ∀ i, MvPolynomial.eval (fun q => A q.1 q.2) (p i) ≠ 0 := by
  classical
  let all : (Fin m ↪ Fin d) ⊕ ι → MvPolynomial (Fin m × Fin d) ℝ :=
    Sum.elim rowMinor p
  have nonzero : ∀ i, ∃ a, MvPolynomial.eval a (all i) ≠ 0 := by
    intro i
    cases i with
    | inr i => exact hp i
    | inl e =>
      let x (z : Fin m × Fin d) : ℝ := if e z.1 = z.2 then 1 else 0
      refine ⟨x, ?_⟩
      change MvPolynomial.eval x (rowMinor e) ≠ 0
      rw [eval_rowMinor]
      have hid : (Matrix.of fun r c : Fin m => x (r, e c)) = 1 := by
        ext r c
        simp [x, Matrix.one_apply]
      simp [hid]
  obtain ⟨x, hx⟩ := generic_exists_of_witness all nonzero
  refine ⟨fun r i => x (r, i), ?_, fun i => hx (.inr i)⟩
  intro e
  apply Matrix.mulVec_injective_of_det_ne_zero
  have hm : MvPolynomial.eval x (rowMinor e) ≠ 0 := hx (.inl e)
  rw [eval_rowMinor] at hm
  exact hm

/-- A full-spark 4-row real matrix can meet any finite family of polynomial
nonvanishing constraints, provided every constraint can be satisfied on its own. -/
theorem exists_full_spark_with {d : ℕ} {ι : Type*} [Fintype ι]
    (p : ι → MvPolynomial (Fin 4 × Fin d) ℝ)
    (hp : ∀ i, ∃ a, MvPolynomial.eval a (p i) ≠ 0) :
    ∃ A : Matrix (Fin 4) (Fin d) ℝ,
      (∀ e : Fin 4 ↪ Fin d, Function.Injective (A.submatrix id e).mulVec) ∧
      ∀ i, MvPolynomial.eval (fun q => A q.1 q.2) (p i) ≠ 0 :=
  exists_full_spark_with_rows p hp

end SparsePartition
