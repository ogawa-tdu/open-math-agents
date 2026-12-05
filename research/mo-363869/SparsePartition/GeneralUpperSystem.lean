import SparsePartition.ThreeSupports

namespace SparsePartition

/-- The first signal has its common coordinates removed. Subtracting the same
common-coordinate signal from every representation enforces this condition. -/
def anchorAllowed {d : ℕ} (S : Fin 3 → Finset (Fin d)) (r : Fin 3) (j : Fin d) : Prop :=
  j ∈ S r ∧ (r = 0 → ¬ ∀ i, j ∈ S i)

instance {d : ℕ} (S : Fin 3 → Finset (Fin d)) (r : Fin 3) (j : Fin d) :
    Decidable (anchorAllowed S r j) := by
  unfold anchorAllowed
  infer_instance

abbrev AnchorIndex {d : ℕ} (S : Fin 3 → Finset (Fin d)) :=
  {q : Fin 3 × Fin d // anchorAllowed S q.1 q.2}

noncomputable instance anchorFintype {d : ℕ} (S : Fin 3 → Finset (Fin d)) :
    Fintype (AnchorIndex S) := Fintype.ofFinite _

/-- Insert the coefficients belonging to representation r into a full signal. -/
def anchorInsert {d : ℕ} {R : Type*} [Zero R] [One R] (S : Fin 3 → Finset (Fin d))
    (r : Fin 3) : Matrix (Fin d) (AnchorIndex S) R :=
  fun j q => if (r,j) = q.val then 1 else 0

theorem anchorInsert_apply {d : ℕ} (S : Fin 3 → Finset (Fin d))
    (r : Fin 3) (w : AnchorIndex S → ℝ) (j : Fin d) :
    (anchorInsert S r).mulVec w j = if h : anchorAllowed S r j then w ⟨(r,j),h⟩ else 0 := by
  classical
  change (∑ q : AnchorIndex S, (if (r,j) = q.val then (1:ℝ) else 0) * w q) = _
  by_cases h : anchorAllowed S r j
  · rw [dif_pos h, Finset.sum_eq_single (⟨(r,j),h⟩ : AnchorIndex S)]
    · simp
    · intro q _ hq
      have hn : (r,j) ≠ q.val := fun e => hq (Subtype.ext e.symm)
      simp [hn]
    · simp
  · rw [dif_neg h]
    apply Finset.sum_eq_zero
    intro q _
    have hn : (r,j) ≠ q.val := by
      intro he
      exact h (show anchorAllowed S (r,j).1 (r,j).2 from he ▸ q.property)
    simp [hn]

/-- The homogeneous equations say that every representation has the same
measurement as representation zero. -/
def anchorSystem {m d : ℕ} {R : Type*} [CommRing R]
    (S : Fin 3 → Finset (Fin d)) (A : Matrix (Fin m) (Fin d) R) :
    Matrix (Fin 3 × Fin m) (AnchorIndex S) R :=
  fun ri j => ((A * anchorInsert S ri.1 - A * anchorInsert S 0 :
    Matrix (Fin m) (AnchorIndex S) R) ri.2 j)

theorem anchorSystem_zero_iff {m d : ℕ} (S : Fin 3 → Finset (Fin d))
    (A : Matrix (Fin m) (Fin d) ℝ) (w : AnchorIndex S → ℝ) :
    (anchorSystem S A).mulVec w = 0 ↔ ∀ i,
      A.mulVec ((anchorInsert S i).mulVec w) = A.mulVec ((anchorInsert S 0).mulVec w) := by
  have row (i : Fin 3) (r : Fin m) :
      (anchorSystem S A).mulVec w (i,r) =
        (A.mulVec ((anchorInsert S i).mulVec w) - A.mulVec ((anchorInsert S 0).mulVec w)) r := by
    let P (u : Fin 3) : Matrix (Fin m) (AnchorIndex S) ℝ := A * anchorInsert S u
    change ((P i - P 0).mulVec w) r = _
    rw [Matrix.sub_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    rfl
  constructor
  · intro hz i
    funext r
    apply sub_eq_zero.mp
    exact (row i r).symm.trans (congrFun hz (i,r))
  · intro he
    funext ⟨i,r⟩
    rw [row, he i, sub_self]
    rfl

noncomputable def anchorPolynomial {m d : ℕ} (S : Fin 3 → Finset (Fin d)) :
    MvPolynomial (Fin m × Fin d) ℝ :=
  let B := anchorSystem S (fun r j => MvPolynomial.X (r,j) : Matrix (Fin m) (Fin d) _)
  (B.transpose * B).det

theorem eval_anchorPolynomial {m d : ℕ} (S : Fin 3 → Finset (Fin d))
    (a : Fin m × Fin d → ℝ) :
    MvPolynomial.eval a (anchorPolynomial S) =
      let B := anchorSystem S (fun r j => a (r,j))
      (B.transpose * B).det := by
  classical
  let ev := MvPolynomial.eval a
  let X : Matrix (Fin m) (Fin d) (MvPolynomial (Fin m × Fin d) ℝ) :=
    fun r j => MvPolynomial.X (r,j)
  let A : Matrix (Fin m) (Fin d) ℝ := fun r j => a (r,j)
  have he : (anchorSystem S X).map ev = anchorSystem S A := by
    ext ⟨i,r⟩ j
    change ev ((∑ l : Fin d, X r l * (if (i,l) = j.val then 1 else 0)) -
      ∑ l : Fin d, X r l * (if (0,l) = j.val then 1 else 0)) =
      (∑ l : Fin d, A r l * (if (i,l) = j.val then 1 else 0)) -
      ∑ l : Fin d, A r l * (if (0,l) = j.val then 1 else 0)
    simp [ev, X, A, apply_ite (MvPolynomial.eval a)]
  change ev (Matrix.det ((anchorSystem S X).transpose * (anchorSystem S X))) = _
  rw [RingHom.map_det]
  congr 1
  ext i j
  change ev (∑ r, (anchorSystem S X) r i * (anchorSystem S X) r j) = _
  simp only [map_sum, map_mul]
  exact Finset.sum_congr rfl fun r _ => congrArg₂ (· * ·) (congrFun (congrFun he r) i)
    (congrFun (congrFun he r) j)

theorem anchor_nonzero_iff {m d : ℕ} (S : Fin 3 → Finset (Fin d))
    (A : Matrix (Fin m) (Fin d) ℝ) :
    MvPolynomial.eval (fun p => A p.1 p.2) (anchorPolynomial S) ≠ 0 ↔
      ∀ w, (anchorSystem S A).mulVec w = 0 → w = 0 := by
  rw [eval_anchorPolynomial]
  let B := anchorSystem S A
  change (B.transpose * B).det ≠ 0 ↔ _
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  change Function.Injective ((B.transpose * B).mulVecLin) ↔ _
  rw [← LinearMap.ker_eq_bot, Matrix.ker_mulVecLin_transpose_mul_self, Submodule.eq_bot_iff]
  rfl

end SparsePartition
