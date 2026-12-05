import SparsePartition.PartitionScheme
import SparsePartition.GeneralOddGeometry

namespace SparsePartition

/-- Three (2p+1)-sets on 3p+3 coordinates. Each private coordinate lies
in exactly one set. Every pair of the other 3p coordinates lies in some set. -/
private theorem odd_block_pattern (p : ℕ) :
    ∃ (U : Fin 3 → Finset (Fin (3*p+3))) (a : Fin 3 ↪ Fin (3*p+3))
        (shared : (Fin 3 × Fin p) ↪ Fin (3*p+3)),
      (∀ i, (U i).card = 2*p+1) ∧
      (∀ i t, a i ∈ U t ↔ i = t) ∧
      (∀ i j, i ≠ j → ∀ v, v ∉ U i → v ∉ U j → ∃ t, v = a t) ∧
      (∀ u v, ∃ t, shared u ∈ U t ∧ shared v ∈ U t) := by
  classical
  let e : ((Fin 3 × Fin p) ⊕ Fin 3) ≃ Fin (3*p+3) :=
    Fintype.equivOfCardEq (by simp)
  let U (i : Fin 3) : Finset (Fin (3*p+3)) :=
    ((((Finset.univ.erase i).product (Finset.univ : Finset (Fin p))).disjSum {i})).map e.toEmbedding
  let a : Fin 3 ↪ Fin (3*p+3) :=
    ⟨fun i => e (.inr i), fun _ _ h => Sum.inr.inj (e.injective h)⟩
  let shared : (Fin 3 × Fin p) ↪ Fin (3*p+3) :=
    ⟨fun v => e (.inl v), fun _ _ h => Sum.inl.inj (e.injective h)⟩
  have mem_shared (i : Fin 3) (v : Fin 3 × Fin p) : shared v ∈ U i ↔ v.1 ≠ i := by
    change e (.inl v) ∈ U i ↔ _
    simp [U]
  have mem_private (i t : Fin 3) : a i ∈ U t ↔ i = t := by
    change e (.inr i) ∈ U t ↔ _
    simp [U]
  refine ⟨U, a, shared, ?_, mem_private, ?_, ?_⟩
  · intro i
    simp [U, Finset.card_erase_of_mem]
  · intro i j hij v hi hj
    obtain ⟨q, rfl⟩ := e.surjective v
    rcases q with w | t
    · have hwi : w.1 = i := by
        by_contra h
        exact hi ((mem_shared i w).mpr h)
      have hwj : w.1 = j := by
        by_contra h
        exact hj ((mem_shared j w).mpr h)
      exact (hij (hwi.symm.trans hwj)).elim
    · exact ⟨t,rfl⟩
  · intro u v
    have avoid : ∀ a b : Fin 3, ∃ t, a ≠ t ∧ b ≠ t := by decide
    obtain ⟨t, hu, hv⟩ := avoid u.1 v.1
    exact ⟨t, (mem_shared t u).mpr hu, (mem_shared t v).mpr hv⟩

/-- Coordinates that are pairwise coactive at a single observation must all
receive different decoder colors. -/
theorem card_le_of_common_fiber_clique {k m n : ℕ} {V : Type*} [Fintype V]
    (A : Matrix (Fin m) (Fin n) ℝ) (c : (Fin m → ℝ) → Fin n → Fin k)
    (hc : SparseDecoder k A c) (e : V ↪ Fin n) (y : Fin m → ℝ)
    (h : ∀ u v, ∃ x : Fin n → ℝ, (supportFin x).card = k ∧ A.mulVec x = y ∧
      e u ∈ supportFin x ∧ e v ∈ supportFin x) : Fintype.card V ≤ k := by
  classical
  have inj : Function.Injective (fun v => c y (e v)) := by
    intro u v he
    obtain ⟨x, hx, hy, hu, hv⟩ := h u v
    obtain ⟨j, _, uniq⟩ := hc x hx (c y (e u))
    apply e.injective
    exact (uniq (e u) ⟨by simpa [supportFin] using hu, by rw [hy]⟩).trans
      (uniq (e v) ⟨by simpa [supportFin] using hv, by rw [hy]; exact he.symm⟩).symm
  simpa using Fintype.card_le_of_injective _ inj


/-- For odd sparsity at least five, a full-spark (3p+1)-row matrix on
3p+3 coordinates cannot separate 2p+1 active coordinates into that many groups. -/
theorem odd_full_spark_impossible {p : ℕ} (hp : 2 ≤ p)
    (A : Matrix (Fin (3*p+1)) (Fin (3*p+3)) ℝ)
    (c : (Fin (3*p+1) → ℝ) → Fin (3*p+3) → Fin (2*p+1))
    (hfull : ∀ e : Fin (3*p+1) ↪ Fin (3*p+3), Function.Injective (A.submatrix id e).mulVec) :
    ¬ SparseDecoder (2*p+1) A c := by
  intro hc
  obtain ⟨U, a, shared, card, ha, hpair, hclique⟩ := odd_block_pattern p
  obtain ⟨x, hx, hy⟩ := exists_three_signals_of_singleton_gaps (by omega) A hfull U a ha hpair
  have bound := card_le_of_common_fiber_clique A c hc shared (A.mulVec (x 0)) (by
    intro u v
    obtain ⟨r, hu, hv⟩ := hclique u v
    exact ⟨x r, by rw [hx r, card r], hy r, by rwa [hx r], by rwa [hx r]⟩)
  simp only [Fintype.card_prod, Fintype.card_fin] at bound
  omega

end SparsePartition
