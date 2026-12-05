import SparsePartition.GeneralLower
import SparsePartition.FiberColoring

namespace SparsePartition

private theorem equal_of_agree_except_one {α : Type*} [DecidableEq α] (S T : Finset α) (p : α)
    (hcard : S.card = T.card) (h : ∀ j, j ≠ p → (j ∈ S ↔ j ∈ T)) : S = T := by
  by_cases hp : p ∈ S
  · symm
    apply Finset.eq_of_subset_of_card_le _ hcard.le
    intro j hj
    by_cases he : j = p
    · simpa [he] using hp
    · exact (h j he).mpr hj
  · apply Finset.eq_of_subset_of_card_le _ hcard.ge
    intro j hj
    have he : j ≠ p := by rintro rfl; exact hp hj
    exact (h j he).mp hj

/-- Observing all but the final two coordinates leaves at most two candidate
supports of any specified size. -/
theorem projection_two_supports (k n : ℕ) :
    ∃ A : Matrix (Fin n) (Fin (n + 2)) ℝ,
      ∀ x : Fin 3 → Fin (n + 2) → ℝ, (∀ i, (supportFin (x i)).card = k) →
        (∀ i, A.mulVec (x i) = A.mulVec (x 0)) →
        ¬ Function.Injective (fun i => supportFin (x i)) := by
  classical
  let inc (i : Fin n) : Fin (n + 2) := ⟨i.val, by omega⟩
  let A : Matrix (Fin n) (Fin (n + 2)) ℝ := fun i j => if j = inc i then 1 else 0
  have row (x : Fin (n + 2) → ℝ) (i : Fin n) : A.mulVec x i = x (inc i) := by
    simp [Matrix.mulVec, dotProduct, A, ite_mul]
  let p : Fin (n + 2) := ⟨n, by omega⟩
  let q : Fin (n + 2) := ⟨n + 1, by omega⟩
  refine ⟨A, ?_⟩
  intro x hc hy hinj
  let bit (i : Fin 3) := decide (p ∈ supportFin (x i))
  have inj : Function.Injective bit := by
    intro i j hbit
    apply hinj
    apply equal_of_agree_except_one _ _ q ((hc i).trans (hc j).symm)
    intro a haq
    by_cases hap : a = p
    · subst a
      by_cases hi : p ∈ supportFin (x i) <;> by_cases hj : p ∈ supportFin (x j) <;>
        simp_all [bit]
    · have hp : a.val ≠ n := fun h => hap (Fin.ext h)
      have hq : a.val ≠ n + 1 := fun h => haq (Fin.ext h)
      let z : Fin n := ⟨a.val, by omega⟩
      have he : inc z = a := Fin.ext rfl
      have hobs := congrFun ((hy i).trans (hy j).symm) z
      simp only [row, he] at hobs
      simp [supportFin, hobs]
  have bad := Fintype.card_le_of_injective _ inj
  simp at bad

/-- Measuring all but two coordinates always suffices for positive sparsity. -/
theorem sparse_feasible_all_but_two {k d : ℕ} (hk : 0 < k) (hd : 2 ≤ d) :
    SparseGroupsFeasible k d (d - 2) := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 2 := ⟨d - 2, by omega⟩
  obtain ⟨A, hA⟩ := projection_two_supports k n
  simpa using sparse_feasible_of_pair_list hk A hA

/-- Throughout the finite-length range up to floor(3k/2)+2, projecting away
exactly two coordinates attains the general kernel-line lower bound. -/
theorem sparse_measurements_iff_short {k d m : ℕ} (hk : 3 ≤ k)
    (hkd : k < d) (hshort : d ≤ 3 * k / 2 + 2) :
    SparseGroupsFeasible k d m ↔ d - 2 ≤ m := by
  constructor
  · intro scheme
    simpa [min_eq_left (by omega : d - 2 ≤ 3 * k / 2)] using
      sparse_requires_min_three_halves hk hkd scheme
  · intro hm
    exact sparse_extra_rows hm (sparse_feasible_all_but_two (by omega) (by omega))

end SparsePartition
