import SparsePartition.Basic

namespace SparsePartition

/-- The coordinates with nonzero real amplitude. -/
noncomputable def supportFin {d : ℕ} (x : Fin d → ℝ) : Finset (Fin d) :=
  Finset.univ.filter fun i => x i ≠ 0

/-- A decoder sees only the ordinary matrix-vector product. Its Boolean
fibers partition all coordinates, with one active coordinate in each fiber. -/
def MatrixFeasible (d m : ℕ) : Prop :=
  ∃ A : Matrix (Fin m) (Fin d) ℝ, ∃ color : (Fin m → ℝ) → Fin d → Bool,
    ∀ x : Fin d → ℝ, (supportFin x).card = 2 →
      ∀ i ∈ supportFin x, ∀ j ∈ supportFin x, i ≠ j →
        color (A.mulVec x) i ≠ color (A.mulVec x) j

private theorem pair_mulVec {d m : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (x : Fin d → ℝ) (i j : Fin d) (hij : i ≠ j)
    (hs : supportFin x = {i, j}) :
    A.mulVec x = obs (fun q t => A t q) i j (x i) (x j) := by
  classical
  funext t
  change (∑ q, A t q * x q) = x i * A t i + x j * A t j
  calc
    _ = ∑ q ∈ supportFin x, A t q * x q := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro q _ hq
      have hz : x q = 0 := by simpa [supportFin] using hq
      simp [hz]
    _ = _ := by rw [hs]; simp [hij, mul_comm]

theorem matrixFeasible_iff (d m : ℕ) : MatrixFeasible d m ↔ Feasible d m := by
  classical
  constructor
  · rintro ⟨A, c, hc⟩
    refine ⟨fun i t => A t i, c, ?_⟩
    intro i j a b hij ha hb
    let x (q : Fin d) : ℝ := if q = i then a else if q = j then b else 0
    have hi : x i = a := by simp [x]
    have hj : x j = b := by simp [x, Ne.symm hij]
    have hs : supportFin x = {i, j} := by
      ext q
      by_cases h : q = i
      · subst q; simp [supportFin, hi, ha]
      by_cases h' : q = j
      · subst q; simp [supportFin, hj, hb]
      · simp [supportFin, x, h, h']
    have he := hc x (by simp [hs, hij]) i (by simp [hs]) j (by simp [hs]) hij
    simpa only [pair_mulVec A x i j hij hs, hi, hj] using he
  · rintro ⟨A, c, hc⟩
    let B : Matrix (Fin m) (Fin d) ℝ := fun t i => A i t
    refine ⟨B, c, ?_⟩
    intro x hcard i hi j hj hij
    obtain ⟨p, q, hpq, hs⟩ := Finset.card_eq_two.mp hcard
    have hp : x p ≠ 0 := by
      have h : p ∈ supportFin x := by simp [hs]
      simpa [supportFin] using h
    have hq : x q ≠ 0 := by
      have h : q ∈ supportFin x := by simp [hs]
      simpa [supportFin] using h
    have he : c (B.mulVec x) p ≠ c (B.mulVec x) q := by
      rw [pair_mulVec B x p q hpq hs]
      exact hc p q (x p) (x q) hpq hp hq
    rw [hs] at hi hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> first | exact he | exact he.symm | contradiction

end SparsePartition
