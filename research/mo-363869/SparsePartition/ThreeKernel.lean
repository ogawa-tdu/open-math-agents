import SparsePartition.Matrix

namespace SparsePartition

/-- Prescribing two zero coordinates in addition to the measured coordinates
still leaves a nontrivial kernel in dimension m + 3. -/
private theorem kernel_away {m : ℕ} (A : Matrix (Fin m) (Fin (m + 3)) ℝ)
    (S : Finset (Fin (m + 3))) (hS : S.card ≤ 2) :
    ∃ v : Fin (m + 3) → ℝ, A.mulVec v = 0 ∧ 0 < (supportFin v).card ∧
      (supportFin v).card ≤ m + 1 ∧ Disjoint S (supportFin v) := by
  classical
  obtain ⟨T, hST, _, hT⟩ := Finset.exists_subsuperset_card_eq
    (Finset.subset_univ S) hS
    (by simp : 2 ≤ (Finset.univ : Finset (Fin (m + 3))).card)
  let coords : (Fin (m + 3) → ℝ) →ₗ[ℝ] (T → ℝ) :=
    LinearMap.pi fun j : T => LinearMap.proj j.val
  let L := A.mulVecLin.prod coords
  have hk : L.ker ≠ ⊥ := by
    intro h
    have hd := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp h)
    simp [Module.finrank_prod, hT] at hd
  obtain ⟨v, hv, hne⟩ := (Submodule.ne_bot_iff _).mp hk
  have he : L v = 0 := hv
  have ha : A.mulVec v = 0 := congrArg Prod.fst he
  have hvT (j : T) : v j.val = 0 := congrArg (fun p => p.2 j) he
  have hsub : supportFin v ⊆ Tᶜ := by
    intro j hj
    apply Finset.mem_compl.mpr
    intro hjT
    exact (show v j ≠ 0 by simpa [supportFin] using hj) (hvT ⟨j, hjT⟩)
  have hcard := Finset.card_le_card hsub
  have hpos : (supportFin v).Nonempty := by
    by_contra hempty
    apply hne
    funext j
    by_contra hn
    exact hempty ⟨j, by simpa [supportFin] using hn⟩
  refine ⟨v, ha, Finset.card_pos.mpr hpos, ?_, ?_⟩
  · simp only [Finset.card_compl, Fintype.card_fin, hT] at hcard
    omega
  · exact Finset.disjoint_left.mpr fun _ hjS hjv => Finset.mem_compl.mp (hsub hjv) (hST hjS)

/-- If a dependence has only one or two active coordinates, a disjoint
dependence either already suffices or can be added without cancellation. -/
private theorem grow_small_kernel {m : ℕ} (A : Matrix (Fin m) (Fin (m + 3)) ℝ)
    (u : Fin (m + 3) → ℝ) (hu : A.mulVec u = 0) (hsmall : (supportFin u).card ≤ 2) :
    ∃ v : Fin (m + 3) → ℝ, A.mulVec v = 0 ∧
      (supportFin u).card < (supportFin v).card ∧ (supportFin v).card ≤ max 4 (m + 1) := by
  classical
  obtain ⟨v, hv, hvpos, hvmax, hd⟩ := kernel_away A (supportFin u) hsmall
  by_cases hv2 : (supportFin v).card ≤ 2
  · have hs : supportFin (u + v) = supportFin u ∪ supportFin v := by
      ext j
      by_cases huj : u j = 0
      · simp [supportFin, huj]
      · have hvj : v j = 0 := by
          by_contra h
          exact Finset.disjoint_left.mp hd (by simpa [supportFin] using huj)
            (by simpa [supportFin] using h)
        simp [supportFin, huj, hvj]
    have hc : (supportFin (u + v)).card = (supportFin u).card + (supportFin v).card := by
      rw [hs, Finset.card_union_of_disjoint hd]
    exact ⟨u + v, by simp [Matrix.mulVec_add, hu, hv], by omega, by omega⟩
  · exact ⟨v, hv, by omega, by omega⟩

/-- Any m + 3 columns in real m-space admit a linear dependence of weight
between three and max(4, m+1), inclusive. -/
theorem kernel_support_three_to_max {m : ℕ} (A : Matrix (Fin m) (Fin (m + 3)) ℝ) :
    ∃ h : Fin (m + 3) → ℝ, A.mulVec h = 0 ∧
      3 ≤ (supportFin h).card ∧ (supportFin h).card ≤ max 4 (m + 1) := by
  have reach (n : ℕ) (hn : n ≤ 3) :
      ∃ h : Fin (m + 3) → ℝ, A.mulVec h = 0 ∧
        n ≤ (supportFin h).card ∧ (supportFin h).card ≤ max 4 (m + 1) := by
    induction n with
    | zero => exact ⟨0, by simp, Nat.zero_le _, by simp [supportFin]⟩
    | succ n ih =>
      obtain ⟨u, hu, hun, humax⟩ := ih (by omega)
      by_cases done_ : n + 1 ≤ (supportFin u).card
      · exact ⟨u, hu, done_, humax⟩
      · obtain ⟨v, hv, huv, hvmax⟩ := grow_small_kernel A u hu (by omega)
        exact ⟨v, hv, by omega, hvmax⟩
  exact reach 3 le_rfl

theorem kernel_support_three_to_succ {m : ℕ} (hm : 3 ≤ m) (A : Matrix (Fin m) (Fin (m + 3)) ℝ) :
    ∃ h : Fin (m + 3) → ℝ, A.mulVec h = 0 ∧
      3 ≤ (supportFin h).card ∧ (supportFin h).card ≤ m + 1 := by
  simpa only [max_eq_right (by omega : 4 ≤ m+1)] using kernel_support_three_to_max A

/-- Any six columns in real three-space have a linear dependence
with exactly three or exactly four nonzero coefficients. -/
theorem kernel_three_or_four (A : Matrix (Fin 3) (Fin 6) ℝ) :
    ∃ h : Fin 6 → ℝ, A.mulVec h = 0 ∧
      3 ≤ (supportFin h).card ∧ (supportFin h).card ≤ 4 :=
  kernel_support_three_to_succ (m := 3) le_rfl A

end SparsePartition
