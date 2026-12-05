import SparsePartition.GeneralUpperCoordinates
import SparsePartition.GeneralWitness
import SparsePartition.ThreeGeneric

namespace SparsePartition

/-- One fixed matrix has at most two possible supports on every observation
fiber, provided the number of rows is at least three halves the sparsity. -/
theorem exists_sparse_pair_list {k m d : ℕ} (hk : 0 < k) (hm : 3*k ≤ 2*m) (hd : m ≤ d) :
    ∃ A : Matrix (Fin m) (Fin d) ℝ, ∀ x : Fin 3 → Fin d → ℝ,
      (∀ r,(supportFin (x r)).card = k) →
      (∀ r,A.mulVec (x r) = A.mulVec (x 0)) →
      ¬ Function.Injective (fun i => supportFin (x i)) := by
  classical
  let I := {S : Fin 3 → Finset (Fin d) //
    (∀ r, (S r).card = k) ∧ (∀ i j, i ≠ j → (S i ∩ S j).card + k ≤ m)}
  let p (S : I) : MvPolynomial (Fin m × Fin d) ℝ := anchorPolynomial S.val
  have witness (S : I) : ∃ a, MvPolynomial.eval a (p S) ≠ 0 := by
    obtain ⟨f, hf, hcommon⟩ := exists_triple_row_embedding (by omega : 0 < m) hm
      S.val S.property.1 S.property.2
    exact anchor_witness_of_labels S.val f hf hcommon
  obtain ⟨A, hspark, hpoly⟩ := exists_full_spark_with_rows p witness
  refine ⟨A, ?_⟩
  intro x hc hy distinct
  let S (i : Fin 3) := supportFin (x i)
  have overlap (i j : Fin 3) (hne : i ≠ j) : (S i ∩ S j).card + k ≤ m := by
    have hu := full_spark_support_union hd A hspark (x i) (x j) ((hy i).trans (hy j).symm)
      (distinct.ne hne)
    have hn := Finset.card_union_add_card_inter (S i) (S j)
    change m < (S i ∪ S j).card at hu
    rw [show (S i).card = k from hc i, show (S j).card = k from hc j] at hn
    omega
  have outside (i : Fin 3) (j : Fin d) (hj : j ∉ S i) : x i j = 0 := by
    simpa [S, supportFin] using hj
  have eq := eq_of_anchor_nonzero S A (hpoly (⟨S, hc, overlap⟩ : I)) x outside hy 1
  exact (by decide : (1 : Fin 3) ≠ 0) (distinct (congrArg supportFin eq))

end SparsePartition
