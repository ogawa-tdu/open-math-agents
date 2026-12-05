import SparsePartition.ThreeColor
import SparsePartition.ThreeGeneric
import SparsePartition.ThreeSupports
import SparsePartition.ThreeSystem
import SparsePartition.ThreeWitness

namespace SparsePartition

/-- A potential obstruction consists of four triples with no common vertex
whose pairwise intersections have at most one element. -/
private def obstruction {d : ℕ} (t : Fin 4 → (Fin 3 ↪ Fin d)) : Prop :=
  (∀ ⦃r s⦄, r ≠ s → ∀ ⦃i j⦄, i ∈ Set.range (t r) → i ∈ Set.range (t s) →
    j ∈ Set.range (t r) → j ∈ Set.range (t s) → i = j) ∧
    ¬ ∃ i, ∀ r, i ∈ Set.range (t r)

/-- Choose the same matrix for all observations and all supports.
In addition to full spark, it excludes every potential four-triple obstruction. -/
private theorem choose_three_sensing_matrix (d : ℕ) :
    ∃ A : Matrix (Fin 4) (Fin d) ℝ,
      (∀ e : Fin 4 ↪ Fin d, Function.Injective (A.submatrix id e).mulVec) ∧
      ∀ t, obstruction t → (fiberSystem A t).det ≠ 0 := by
  classical
  let I := {t : Fin 4 → (Fin 3 ↪ Fin d) // obstruction t}
  let p (t : I) := fiberPolynomial t.val
  have witnesses (t : I) : ∃ a, MvPolynomial.eval a (p t) ≠ 0 := by
    obtain ⟨B, hz, hinj⟩ := exists_four_witness t.val t.property.1 t.property.2
    refine ⟨fun q => B q.1 q.2, ?_⟩
    change MvPolynomial.eval (fun q : Fin 4 × Fin d => B q.1 q.2) (fiberPolynomial t.val) ≠ 0
    rw [eval_fiberPolynomial]
    exact fiberSystem_witness_det t.val B hz hinj
  obtain ⟨A, hspark, hpoly⟩ := exists_full_spark_with p witnesses
  refine ⟨A, hspark, ?_⟩
  intro t ht
  have h := hpoly (⟨t, ht⟩ : I)
  simpa only [p, eval_fiberPolynomial] using h

/-- Four noiseless real observations suffice to split every exactly-three-sparse
signal into three groups, each containing exactly one active coordinate. -/
theorem three_feasible_four {d : ℕ} (hd : 6 ≤ d) : ThreeGroupsFeasible d 4 := by
  classical
  obtain ⟨A, hspark, hdet⟩ := choose_three_sensing_matrix d
  have small (y : Fin 4 → ℝ) (S : Finset (Fin d)) (hS : S ∈ threeCandidates A y)
      (T : Finset (Fin d)) (hT : T ∈ threeCandidates A y) (hne : S ≠ T) :
      (S ∩ T).card ≤ 1 := by
    obtain ⟨x,hx,hxy,rfl⟩ := mem_threeCandidates.mp hS
    obtain ⟨z,hz,hzy,rfl⟩ := mem_threeCandidates.mp hT
    exact three_support_overlap (by omega) A hspark x z hx hz (hxy.trans hzy.symm) hne
  refine three_feasible_of_candidates A ?_ small
  intro y S hS
  choose x hx hy hs using fun i => mem_threeCandidates.mp (hS i)
  have hcard (i : Fin 4) : (S i).card = 3 := by rw [← hs i]; exact hx i
  let t (i : Fin 4) := enumerateSupport (S i) (hcard i)
  have range_iff (r : Fin 4) (j : Fin d) : j ∈ Set.range (t r) ↔ j ∈ S r :=
    mem_range_enumerateSupport (S r) (hcard r) j
  by_contra none
  have hbad : obstruction t := by
    constructor
    · intro r s hrs i j hir his hjr hjs
      apply Finset.card_le_one_iff.mp (small y (S r) (hS r) (S s) (hS s) (S.injective.ne hrs))
      · exact Finset.mem_inter.mpr ⟨(range_iff r i).mp hir, (range_iff s i).mp his⟩
      · exact Finset.mem_inter.mpr ⟨(range_iff r j).mp hjr, (range_iff s j).mp hjs⟩
    · rintro ⟨j, hj⟩
      exact none ⟨j, fun r => (range_iff r j).mp (hj r)⟩
  have on_support (r : Fin 4) (j : Fin d) : x r j ≠ 0 ↔ j ∈ S r := by
    rw [← hs r]
    simp [supportFin]
  have common (r : Fin 4) :
      (A.submatrix id (t r)).mulVec (fun j => x r (t r j)) = y := by
    rw [mulVec_on_support A (t r) (x r)
      (fun j hj => (range_iff r j).mpr ((on_support r j).mp hj))]
    exact hy r
  have zero := fiberSystem_coeff_zero A t (hdet t hbad) y (fun r j => x r (t r j)) common
  exact ((on_support 0 (t 0 0)).mpr ((range_iff 0 _).mp ⟨0, rfl⟩)) (zero 0 0)

end SparsePartition
