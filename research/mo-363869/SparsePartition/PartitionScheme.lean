import SparsePartition.Matrix

namespace SparsePartition

/-- From the measurement alone, assign a color to every coordinate so that
each color occurs exactly once on the support of every exactly k-sparse input. -/
def SparseDecoder (k : ℕ) {d m : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (c : (Fin m → ℝ) → Fin d → Fin k) : Prop :=
  ∀ x : Fin d → ℝ, (supportFin x).card = k →
    ∀ b : Fin k, ∃! i, x i ≠ 0 ∧ c (A.mulVec x) i = b

/-- A single real matrix and a single observation-dependent partition work for all inputs. -/
def SparseGroupsFeasible (k d m : ℕ) : Prop :=
  ∃ (A : Matrix (Fin m) (Fin d) ℝ) (c : (Fin m → ℝ) → Fin d → Fin k), SparseDecoder k A c

/-- Extending an input by zero along an arbitrary coordinate embedding
transfers its decoder to exactly the corresponding column submatrix. -/
theorem decoder_restrict_embedding {k d D m : ℕ} (A : Matrix (Fin m) (Fin D) ℝ)
    (c : (Fin m → ℝ) → Fin D → Fin k) (hc : SparseDecoder k A c) (e : Fin d ↪ Fin D) :
    SparseDecoder k (A.submatrix id e) (fun y i => c y (e i)) := by
  classical
  -- Multiplication by E extends a signal by zero, and A * E is its sensing matrix.
  let E : Matrix (Fin D) (Fin d) ℝ := fun j i => if e i = j then 1 else 0
  have on_image (x : Fin d → ℝ) (i : Fin d) : E.mulVec x (e i) = x i := by
    change (∑ z, (if e z = e i then (1 : ℝ) else 0) * x z) = x i
    simp [ite_mul]
  have active_preimage (x : Fin d → ℝ) (j : Fin D) (hn : E.mulVec x j ≠ 0) :
      ∃ i, e i = j := by
    by_contra! hnone
    apply hn
    change (∑ z, (if e z = j then (1 : ℝ) else 0) * x z) = 0
    simp [hnone]
  have support_extend (x : Fin d → ℝ) :
      supportFin (E.mulVec x) = (supportFin x).map e := by
    ext j
    simp only [supportFin, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · intro hj
      obtain ⟨i, rfl⟩ := active_preimage x j hj
      exact ⟨i, (on_image x i) ▸ hj, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      simpa only [on_image] using hi
  have mat : A * E = A.submatrix id e := by
    ext r i
    change (∑ j, A r j * (if e i = j then 1 else 0)) = A r (e i)
    simp [mul_ite]
  intro x hx b
  obtain ⟨j, ⟨hj, hcolor⟩, hu⟩ := hc (E.mulVec x) (by simpa [support_extend] using hx) b
  obtain ⟨i, rfl⟩ := active_preimage x j hj
  rw [Matrix.mulVec_mulVec, mat] at hcolor hu
  refine ⟨i, ⟨(on_image x i) ▸ hj, hcolor⟩, ?_⟩
  rintro z ⟨hz, hcz⟩
  apply e.injective
  apply hu (e z)
  exact ⟨by simpa only [on_image] using hz, hcz⟩

/-- Restrict a larger sensing scheme to signals supported on its first d coordinates. -/
theorem sparse_restrict_coordinates {k d D m : ℕ} (hd : d ≤ D)
    (h : SparseGroupsFeasible k D m) : SparseGroupsFeasible k d m := by
  obtain ⟨A, c, hc⟩ := h
  let e : Fin d ↪ Fin D := ⟨fun i => ⟨i.val, Nat.lt_of_lt_of_le i.isLt hd⟩,
    fun _ _ h => Fin.ext (congrArg (fun j : Fin D => j.val) h)⟩
  exact ⟨A.submatrix id e, _, decoder_restrict_embedding A c hc e⟩

/-- Additional measurement rows may be filled with zeros. -/
theorem sparse_extra_rows {k d m M : ℕ} (hm : m ≤ M)
    (h : SparseGroupsFeasible k d m) : SparseGroupsFeasible k d M := by
  obtain ⟨A, c, hc⟩ := h
  let e (t : Fin m) : Fin M := ⟨t.val, Nat.lt_of_lt_of_le t.isLt hm⟩
  let B : Matrix (Fin M) (Fin d) ℝ :=
    fun t i => if h : t.val < m then A ⟨t.val, h⟩ i else 0
  have row (t : Fin m) : B (e t) = A t := by
    funext i
    simp [B, e, t.isLt]
  have obs_eq (x : Fin d → ℝ) : (fun t => B.mulVec x (e t)) = A.mulVec x := by
    funext t
    change B (e t) ⬝ᵥ x = A t ⬝ᵥ x
    rw [row]
  refine ⟨B, fun y => c (fun t => y (e t)), ?_⟩
  intro x hx b
  simpa only [obs_eq] using hc x hx b

end SparsePartition
