import SparsePartition.Matrix

namespace SparsePartition

/-- Enumeration of a support of prescribed cardinality, with no repeated indices. -/
noncomputable def enumerateSupport {d k : ℕ} (S : Finset (Fin d)) (hS : S.card = k) :
    Fin k ↪ Fin d :=
  (Fintype.equivFinOfCardEq (by simpa using hS : Fintype.card S = k)).symm.toEmbedding.trans
    (Function.Embedding.subtype fun i => i ∈ S)

theorem mem_range_enumerateSupport {d k : ℕ} (S : Finset (Fin d)) (hS : S.card = k)
    (j : Fin d) : j ∈ Set.range (enumerateSupport S hS) ↔ j ∈ S := by
  classical
  constructor
  · rintro ⟨i, rfl⟩
    exact ((Fintype.equivFinOfCardEq (by simpa using hS : Fintype.card S = k)).symm i).property
  · intro h
    let e := Fintype.equivFinOfCardEq (by simpa using hS : Fintype.card S = k)
    refine ⟨e ⟨j,h⟩, ?_⟩
    change ((e.symm (e ⟨j,h⟩) : S) : Fin d) = j
    simp

theorem mulVec_on_support {d m k : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (e : Fin k ↪ Fin d) (x : Fin d → ℝ) (hx : ∀ j, x j ≠ 0 → j ∈ Set.range e) :
    (A.submatrix id e).mulVec (fun i => x (e i)) = A.mulVec x := by
  classical
  funext r
  change (∑ i : Fin k, A r (e i) * x (e i)) = ∑ j, A r j * x j
  calc
    _ = ∑ j ∈ Finset.univ.map e, A r j * x j := by simp
    _ = _ := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro j _ hj
      have hz : x j = 0 := by
        by_contra h
        obtain ⟨i, rfl⟩ := hx j h
        exact hj (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩)
      simp [hz]

/-- Two different supports in the same observation fiber must together use
more than m coordinates when every m-column submatrix is injective. -/
theorem full_spark_support_union {m d : ℕ} (hd : m ≤ d) (A : Matrix (Fin m) (Fin d) ℝ)
    (hspark : ∀ e : Fin m ↪ Fin d, Function.Injective (A.submatrix id e).mulVec)
    (x z : Fin d → ℝ) (hy : A.mulVec x = A.mulVec z) (hne : supportFin x ≠ supportFin z) :
    m < (supportFin x ∪ supportFin z).card := by
  classical
  by_contra! hsmall
  obtain ⟨Q, hsub, _, hQ⟩ := Finset.exists_subsuperset_card_eq
    (Finset.subset_univ (supportFin x ∪ supportFin z)) hsmall
    (by simpa only [Finset.card_univ, Fintype.card_fin] using hd :
      m ≤ (Finset.univ : Finset (Fin d)).card)
  let e := enumerateSupport Q hQ
  have inQ (w : Fin d → ℝ) (hw : supportFin w ⊆ Q) :
      ∀ j, w j ≠ 0 → j ∈ Set.range e := by
    intro j h
    exact (mem_range_enumerateSupport Q hQ j).mpr (hw (by simpa [supportFin] using h))
  have cx := inQ x (fun _ h => hsub (Finset.mem_union_left _ h))
  have cz := inQ z (fun _ h => hsub (Finset.mem_union_right _ h))
  have eq := hspark e ((mulVec_on_support A e x cx).trans (hy.trans (mulVec_on_support A e z cz).symm))
  apply hne
  congr 1
  funext j
  by_cases hj : j ∈ Set.range e
  · obtain ⟨i,rfl⟩ := hj
    exact congrFun eq i
  · have h₁ : x j = 0 := by by_contra h; exact hj (cx j h)
    have h₂ : z j = 0 := by by_contra h; exact hj (cz j h)
    exact h₁.trans h₂.symm

/-- Different exactly-three-sparse supports in one fiber of a full-spark
four-row matrix have at most one coordinate in common. -/
theorem three_support_overlap {d : ℕ} (hd : 4 ≤ d) (A : Matrix (Fin 4) (Fin d) ℝ)
    (hspark : ∀ e : Fin 4 ↪ Fin d, Function.Injective (A.submatrix id e).mulVec)
    (x z : Fin d → ℝ) (hx : (supportFin x).card = 3) (hz : (supportFin z).card = 3)
    (hy : A.mulVec x = A.mulVec z) (hne : supportFin x ≠ supportFin z) :
    (supportFin x ∩ supportFin z).card ≤ 1 := by
  have hlarge := full_spark_support_union hd A hspark x z hy hne
  have hcard := Finset.card_union_add_card_inter (supportFin x) (supportFin z)
  omega

end SparsePartition
