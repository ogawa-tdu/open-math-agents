import SparsePartition.ThreeSupports

namespace SparsePartition

/-- All dependences of weight at most m fit on one pair of coordinates if
weights from three through m are excluded. -/
theorem small_dependences_on_pair {m d : ℕ} (hm : 4 ≤ m)
    (A : Matrix (Fin m) (Fin d) ℝ)
    (hclean : ∀ h : Fin d → ℝ, A.mulVec h = 0 → 3 ≤ (supportFin h).card →
      (supportFin h).card ≤ m → False) :
    ∃ S : Finset (Fin d), S.card ≤ 2 ∧ ∀ v : Fin d → ℝ, A.mulVec v = 0 →
      (supportFin v).card ≤ m → supportFin v ⊆ S := by
  classical
  let F := Finset.univ.filter fun S : Finset (Fin d) =>
    S.card ≤ 2 ∧ ∃ u : Fin d → ℝ, A.mulVec u = 0 ∧ supportFin u = S
  have hF : F.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    exact ⟨by simp, 0, by simp, by simp [supportFin]⟩
  obtain ⟨S, hS, hmax⟩ := F.exists_max_image Finset.card hF
  obtain ⟨hS2, u, hzu, rfl⟩ := (Finset.mem_filter.mp hS).2
  refine ⟨supportFin u, hS2, ?_⟩
  intro v hzv hv
  have hv2 : (supportFin v).card ≤ 2 := by
    by_contra! hlarge
    exact hclean v hzv (by omega) hv
  let bad := Finset.univ.image (fun j : Fin d => -(u j) / v j)
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad
  have supp : supportFin (u + t • v) = supportFin u ∪ supportFin v := by
    ext j
    by_cases hj : v j = 0
    · simp [supportFin, hj]
    · have hn : u j + t * v j ≠ 0 := by
        intro he
        apply ht
        refine Finset.mem_image.mpr ⟨j, Finset.mem_univ _, (div_eq_iff hj).mpr ?_⟩
        linarith
      simp [supportFin, hj, hn]
  have hz : A.mulVec (u + t • v) = 0 := by
    simp [Matrix.mulVec_add, Matrix.mulVec_smul, hzu, hzv]
  have h2 : (supportFin (u + t • v)).card ≤ 2 := by
    by_contra! hlarge
    apply hclean _ hz (by omega)
    rw [supp]
    exact (Finset.card_union_le _ _).trans (by omega)
  have hsum : supportFin (u + t • v) ∈ F :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2, u + t • v, hz, rfl⟩
  have hcard := hmax _ hsum
  rw [supp] at hcard
  have equality : supportFin u = supportFin u ∪ supportFin v :=
    Finset.eq_of_subset_of_card_le Finset.subset_union_left hcard
  intro j hj
  rw [equality]
  exact Finset.mem_union_right _ hj

/-- Choose columns outside a forbidden set, on which there is no short kernel
vector. Every square submatrix of the selected columns is injective. -/
theorem exists_indep_columns_away {m d n : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (S : Finset (Fin d)) (enough : n ≤ Sᶜ.card)
    (hzero : ∀ v : Fin d → ℝ, A.mulVec v = 0 → (supportFin v).card ≤ m →
      Disjoint S (supportFin v) → v = 0) :
    ∃ e : Fin n ↪ Fin d, (∀ i, e i ∉ S) ∧ ∀ f : Fin m ↪ Fin n,
      Function.Injective (((A.submatrix id e).submatrix id f).mulVec) := by
  classical
  obtain ⟨e, he⟩ := Function.Embedding.exists_of_card_le_finset
    (by simpa using enough : Fintype.card (Fin n) ≤ Sᶜ.card)
  refine ⟨e, fun i => Finset.mem_compl.mp (he ⟨i, rfl⟩), ?_⟩
  intro f v w hobs
  let g := f.trans e
  let z (j : Fin d) : ℝ := if hj : j ∈ Set.range g then (v - w) (Classical.choose hj) else 0
  have on_image (i : Fin m) : z (g i) = (v - w) i := by
    have mem : g i ∈ Set.range g := ⟨i, rfl⟩
    simp only [z, dif_pos mem]
    exact congrArg (v - w) (g.injective (Classical.choose_spec mem))
  have in_range (j : Fin d) (hj : z j ≠ 0) : j ∈ Set.range g := by
    by_contra hn
    exact hj (dif_neg hn)
  have hz : A.mulVec z = 0 := by
    rw [← mulVec_on_support A g z in_range]
    simp only [on_image]
    change ((A.submatrix id e).submatrix id f).mulVec (v - w) = 0
    rw [Matrix.mulVec_sub, hobs, sub_self]
  have hcard : (supportFin z).card ≤ m := by
    have hs : supportFin z ⊆ Finset.univ.map g := by
      intro j hj
      obtain ⟨i, rfl⟩ := in_range j (by simpa [supportFin] using hj)
      exact Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩
    simpa using Finset.card_le_card hs
  have disj : Disjoint S (supportFin z) := by
    apply Finset.disjoint_left.mpr
    intro j hS' hj
    obtain ⟨i, rfl⟩ := in_range j (by simpa [supportFin] using hj)
    exact Finset.mem_compl.mp (he ⟨f i, rfl⟩) hS'
  have zero := hzero z hz hcard disj
  funext i
  apply sub_eq_zero.mp
  exact (on_image i).symm.trans (congrFun zero (g i))

theorem zero_of_support_disjoint {d : ℕ} (S : Finset (Fin d)) (v : Fin d → ℝ)
    (hsub : supportFin v ⊆ S) (hdis : Disjoint S (supportFin v)) : v = 0 := by
  funext i
  by_contra hn
  have hi : i ∈ supportFin v := by simpa [supportFin] using hn
  exact Finset.disjoint_left.mp hdis (hsub hi) hi

/-- If a matrix on at least m+4 coordinates has no dependence of weight
between 3 and m, it has m+2 columns in which every m columns are independent. -/
theorem exists_clean_submatrix {m d : ℕ} (hm : 4 ≤ m) (hd : m + 4 ≤ d)
    (A : Matrix (Fin m) (Fin d) ℝ)
    (hclean : ∀ h : Fin d → ℝ, A.mulVec h = 0 → 3 ≤ (supportFin h).card →
      (supportFin h).card ≤ m → False) :
    ∃ e : Fin (m + 2) ↪ Fin d, ∀ f : Fin m ↪ Fin (m + 2),
      Function.Injective (((A.submatrix id e).submatrix id f).mulVec) := by
  classical
  obtain ⟨S, hS, hsub⟩ := small_dependences_on_pair hm A hclean
  have enough : m + 2 ≤ Sᶜ.card := by
    rw [Finset.card_compl, Fintype.card_fin]
    omega
  obtain ⟨e, _, he⟩ := exists_indep_columns_away A S enough
    (fun v hz hv => zero_of_support_disjoint S v (hsub v hz hv))
  exact ⟨e, he⟩

end SparsePartition
