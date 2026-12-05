import SparsePartition.GeneralUpperSystem

namespace SparsePartition

/-- A coordinate labeling gives a witness matrix by sending each column
to its associated standard basis vector. -/
theorem anchor_witness_of_labels {m d : ℕ} (S : Fin 3 → Finset (Fin d))
    (f : Fin d → Fin m) (hinj : ∀ i, Set.InjOn f (↑(S i)))
    (hcommon : ∀ r : Fin m, (∀ i, r ∈ (S i).image f) →
      ∃ j, (∀ i, j ∈ S i) ∧ f j = r) :
    ∃ a : Fin m × Fin d → ℝ, MvPolynomial.eval a (anchorPolynomial S) ≠ 0 := by
  classical
  let A : Matrix (Fin m) (Fin d) ℝ := fun r j => if f j = r then 1 else 0
  refine ⟨fun p => A p.1 p.2, (anchor_nonzero_iff S A).mpr ?_⟩
  intro w hw
  let x (i : Fin 3) := (anchorInsert S i).mulVec w
  have same (i : Fin 3) : A.mulVec (x i) = A.mulVec (x 0) :=
    (anchorSystem_zero_iff S A w).mp hw i
  have outside (i : Fin 3) (j : Fin d) (hj : j ∉ S i) : x i j = 0 := by
    have h : ¬anchorAllowed S i j := fun h => hj h.1
    simp [x, anchorInsert_apply, h]
  have at_col (i : Fin 3) (j : Fin d) (hj : j ∈ S i) : A.mulVec (x i) (f j) = x i j := by
    change (∑ l : Fin d, (if f l = f j then (1:ℝ) else 0) * x i l) = _
    rw [Finset.sum_eq_single j]
    · simp
    · intro l _ hlj
      by_cases hl : l ∈ S i
      · have he : f l ≠ f j := fun h => hlj (hinj i hl hj h)
        simp [he]
      · simp [outside i l hl]
    · simp
  have image_mem (r : Fin m) (hne : A.mulVec (x 0) r ≠ 0) (i : Fin 3) :
      r ∈ (S i).image f := by
    by_contra hn
    apply hne
    rw [← same i]
    change (∑ j : Fin d, (if f j = r then (1:ℝ) else 0) * x i j) = 0
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : j ∈ S i
    · have he : f j ≠ r := fun h => hn (Finset.mem_image.mpr ⟨j,hj,h⟩)
      simp [he]
    · simp [outside i j hj]
  funext q
  let i := q.val.1
  let j := q.val.2
  have hj : j ∈ S i := q.property.1
  have hvalue : x i j = w q := by
    change (anchorInsert S i).mulVec w j = _
    rw [anchorInsert_apply, dif_pos q.property]
  by_contra hn
  have hne : A.mulVec (x 0) (f j) ≠ 0 := by
    rwa [← same i, at_col i j hj, hvalue]
  obtain ⟨v,hv,he⟩ := hcommon (f j) (image_mem (f j) hne)
  apply hne
  rw [← he, at_col 0 v (hv 0)]
  have h : ¬anchorAllowed S 0 v := fun h => h.2 rfl hv
  simp [x, anchorInsert_apply, h]

/-- An invertible anchored system forces any three representations supported
on the prescribed sets to agree, after subtracting the common part. -/
theorem eq_of_anchor_nonzero {m d : ℕ} (S : Fin 3 → Finset (Fin d))
    (A : Matrix (Fin m) (Fin d) ℝ)
    (hreg : MvPolynomial.eval (fun p => A p.1 p.2) (anchorPolynomial S) ≠ 0)
    (x : Fin 3 → Fin d → ℝ) (hs : ∀ i j, j ∉ S i → x i j = 0)
    (hy : ∀ i, A.mulVec (x i) = A.mulVec (x 0)) : ∀ i, x i = x 0 := by
  classical
  let z (j : Fin d) := if ∀ r, j ∈ S r then x 0 j else 0
  let w : AnchorIndex S → ℝ := fun q => x q.val.1 q.val.2 - z q.val.2
  have extend_w (r : Fin 3) : (anchorInsert S r).mulVec w = x r - z := by
    funext j
    rw [anchorInsert_apply]
    by_cases h : anchorAllowed S r j
    · rw [dif_pos h]
      rfl
    · rw [dif_neg h]
      change 0 = x r j - z j
      by_cases hj : j ∈ S r
      · by_cases hr : r = 0
        · subst r
          have hall : ∀ i, j ∈ S i := by
            by_contra hn
            exact h ⟨hj, fun _ => hn⟩
          simp [z, hall]
        · exact (h ⟨hj, fun eq => (hr eq).elim⟩).elim
      · have hn : ¬∀ i, j ∈ S i := fun hh => hj (hh r)
        simp [hs r j hj,z,hn]
  have wz := (anchor_nonzero_iff S A).mp hreg w <| (anchorSystem_zero_iff S A w).mpr <| by
    intro i
    rw [extend_w i, extend_w 0, Matrix.mulVec_sub, Matrix.mulVec_sub, hy i]
  have hx (r : Fin 3) : x r = z := by
    apply sub_eq_zero.mp
    rw [← extend_w, wz, Matrix.mulVec_zero]
  exact fun i => (hx i).trans (hx 0).symm

end SparsePartition
