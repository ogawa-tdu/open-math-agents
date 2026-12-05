import SparsePartition.GeneralOddClean

namespace SparsePartition

private theorem drop_one_of_pair {m d : ℕ} (hd : m + 3 ≤ d)
    (A : Matrix (Fin m) (Fin d) ℝ) (i j : Fin d) (hn : ¬ ∀ r, A r i = 0)
    (hsub : ∀ v : Fin d → ℝ, A.mulVec v = 0 → (supportFin v).card ≤ m →
      supportFin v ⊆ {i, j}) :
    ∃ e : Fin (m + 2) ↪ Fin d, ∀ f : Fin m ↪ Fin (m + 2),
      Function.Injective (((A.submatrix id e).submatrix id f).mulVec) := by
  classical
  have enough : m + 2 ≤ ({j} : Finset (Fin d))ᶜ.card := by
    simp only [Finset.card_compl, Finset.card_singleton, Fintype.card_fin]
    omega
  have hzero (v : Fin d → ℝ) (hz : A.mulVec v = 0) (hv : (supportFin v).card ≤ m)
      (hdis : Disjoint ({j} : Finset (Fin d)) (supportFin v)) : v = 0 := by
    have outside (a : Fin d) (ha : a ≠ i) : v a = 0 := by
      by_contra hne
      have hmem : a ∈ supportFin v := by simpa [supportFin] using hne
      have hpair := hsub v hz hv hmem
      have haj : a = j := by simpa [ha] using hpair
      exact Finset.disjoint_left.mp hdis (by simp [haj]) hmem
    obtain ⟨r, hr⟩ := not_forall.mp hn
    have prod : A r i * v i = 0 := calc
      _ = ∑ a, A r a * v a := by
        symm
        apply Finset.sum_eq_single i
        · intro a _ hne
          simp [outside a hne]
        · simp
      _ = 0 := congrFun hz r
    have vi := (mul_eq_zero.mp prod).resolve_left hr
    funext a
    by_cases ha : a = i
    · simpa [ha] using vi
    · exact outside a ha
  obtain ⟨e, _, hfull⟩ := exists_indep_columns_away A {j} enough hzero
  exact ⟨e, hfull⟩

/-- With m+3 columns available and no dependences of weights 3 through m,
there are either m+2 full-spark columns, or two zero columns and m+1
full-spark columns outside them. -/
theorem clean_or_two_zero_columns {m d : ℕ} (hm : 4 ≤ m) (hd : m + 3 ≤ d)
    (A : Matrix (Fin m) (Fin d) ℝ)
    (hclean : ∀ h : Fin d → ℝ, A.mulVec h = 0 → 3 ≤ (supportFin h).card →
      (supportFin h).card ≤ m → False) :
    (∃ e : Fin (m + 2) ↪ Fin d, ∀ f : Fin m ↪ Fin (m + 2),
      Function.Injective (((A.submatrix id e).submatrix id f).mulVec)) ∨
    (∃ (i j : Fin d) (e : Fin (m + 1) ↪ Fin d), i ≠ j ∧
      (∀ r, A r i = 0) ∧ (∀ r, A r j = 0) ∧ (∀ a, e a ≠ i ∧ e a ≠ j) ∧
      (∀ f : Fin m ↪ Fin (m + 1), Function.Injective (((A.submatrix id e).submatrix id f).mulVec))) := by
  classical
  obtain ⟨S, hS, hsub⟩ := small_dependences_on_pair hm A hclean
  have enough (n : ℕ) (hn : n + S.card ≤ d) : n ≤ Sᶜ.card := by
    rw [Finset.card_compl, Fintype.card_fin]
    omega
  have hzero (v : Fin d → ℝ) (hz : A.mulVec v = 0) (hv : (supportFin v).card ≤ m) :=
    zero_of_support_disjoint S v (hsub v hz hv)
  by_cases hsmall : S.card ≤ 1
  · obtain ⟨e, _, he⟩ := exists_indep_columns_away A S (enough (m + 2) (by omega)) hzero
    exact Or.inl ⟨e, he⟩
  · obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp (by omega : S.card = 2)
    by_cases hzi : ∀ r, A r i = 0
    · by_cases hzj : ∀ r, A r j = 0
      · obtain ⟨e, havoid, he⟩ := exists_indep_columns_away A {i,j}
          (enough (m + 1) (by omega)) hzero
        exact Or.inr ⟨i, j, e, hij, hzi, hzj, fun a => by simpa using havoid a, he⟩
      · exact Or.inl (drop_one_of_pair hd A j i hzj (by simpa [Finset.pair_comm j i] using hsub))
    · exact Or.inl (drop_one_of_pair hd A i j hzi hsub)

end SparsePartition
