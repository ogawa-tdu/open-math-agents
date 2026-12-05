import SparsePartition.Matrix

namespace SparsePartition

/-- Seven differences between the first eight coordinates, with the two
remaining coordinates ignored. Every fiber on the first eight coordinates
is a translate of the line of constant vectors. -/
theorem exists_five_boundary_matrix :
    ∃ A : Matrix (Fin 7) (Fin 10) ℝ, ∀ x z : Fin 10 → ℝ,
      A.mulVec x = A.mulVec z → ∀ j : Fin 10, j.val < 8 → x j - z j = x 7 - z 7 := by
  let inc (r : Fin 7) : Fin 10 := ⟨r.val, by omega⟩
  let A : Matrix (Fin 7) (Fin 10) ℝ :=
    fun r j => (if inc r = j then 1 else 0) - (if (7 : Fin 10) = j then 1 else 0)
  have row (x : Fin 10 → ℝ) (r : Fin 7) : A.mulVec x r = x (inc r) - x 7 := by
    simp [A, Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib, ite_mul]
  refine ⟨A, ?_⟩
  intro x z hx j hj
  by_cases ht : j.val < 7
  · let r : Fin 7 := ⟨j.val, ht⟩
    have he : inc r = j := Fin.ext rfl
    have eq := congrFun hx r
    rw [row, row, he] at eq
    linarith
  · have he : j = 7 := Fin.ext (by change j.val = 7; omega)
    rw [he]

end SparsePartition
