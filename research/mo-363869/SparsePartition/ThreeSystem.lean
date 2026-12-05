import Mathlib

namespace SparsePartition

/-- The four blocks enforce A_{Sᵤ}vᵤ = y. In column block u, slot 0
stores yᵤ and the three successor slots store vᵤ. -/
def fiberSystem {d : ℕ} {K : Type*} [CommRing K] (A : Matrix (Fin 4) (Fin d) K)
    (t : Fin 4 → (Fin 3 ↪ Fin d)) : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) K :=
  fun i j => Fin.cases (if i.2 = j.1 then -1 else 0)
    (fun k => if i.1 = j.1 then A i.2 (t j.1 k) else 0) j.2

private theorem fiberSystem_apply {d : ℕ} (A : Matrix (Fin 4) (Fin d) ℝ)
    (t : Fin 4 → (Fin 3 ↪ Fin d)) (w : Fin 4 × Fin 4 → ℝ) (i r : Fin 4) :
    (fiberSystem A t).mulVec w (i,r) =
      -w (r,0) + (A.submatrix id (t i)).mulVec (fun k => w (i,k.succ)) r := by
  classical
  change (∑ j : Fin 4 × Fin 4, fiberSystem A t (i,r) j * w j) = _
  rw [Fintype.sum_prod_type]
  have block (j : Fin 4) :
      (∑ k : Fin 4, fiberSystem A t (i,r) (j,k) * w (j,k)) =
        (if j = r then -w (j,0) else 0) +
        (if j = i then (A.submatrix id (t j)).mulVec (fun k => w (j,k.succ)) r else 0) := by
    rw [Fin.sum_univ_succ]
    by_cases hj : j = i <;> by_cases hr : j = r <;>
      simp [fiberSystem, Matrix.mulVec, dotProduct, Matrix.submatrix, hj, hr,
        eq_comm, ite_mul]
    simp [Ne.symm hr, Ne.symm hj]
  simp_rw [block, Finset.sum_add_distrib]
  simp

theorem fiberSystem_witness_det {d : ℕ} (t : Fin 4 → (Fin 3 ↪ Fin d))
    (A : Matrix (Fin 4) (Fin d) ℝ) (hz : ∀ i j, A i (t i j) = 0)
    (hinj : ∀ i, Function.Injective (A.submatrix id (t i)).mulVec) :
    (fiberSystem A t).det ≠ 0 := by
  apply isUnit_iff_ne_zero.mp
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro u v h
  have eq (i r : Fin 4) := congrFun h (i,r)
  simp only [fiberSystem_apply] at eq
  have zero_row (i : Fin 4) (w : Fin 3 → ℝ) : (A.submatrix id (t i)).mulVec w i = 0 := by
    simp [Matrix.mulVec, dotProduct, Matrix.submatrix, hz]
  have same_y (r : Fin 4) : u (r,0) = v (r,0) := by
    simpa only [zero_row, add_zero, neg_inj] using eq r r
  have same_coeff (i : Fin 4) : (fun k : Fin 3 => u (i,k.succ)) = fun k => v (i,k.succ) := by
    apply hinj i
    funext r
    exact add_left_cancel (show -u (r,0) + _ = -u (r,0) + _ from by
      simpa only [← same_y r] using eq i r)
  funext ⟨i,k⟩
  cases k using Fin.cases with
  | zero => exact same_y i
  | succ k => exact congrFun (same_coeff i) k

/-- The determinant is a polynomial in the original matrix entries. -/
noncomputable def fiberPolynomial {d : ℕ} (t : Fin 4 → (Fin 3 ↪ Fin d)) :
    MvPolynomial (Fin 4 × Fin d) ℝ :=
  (fiberSystem (fun r j => MvPolynomial.X (r,j)) t).det

theorem eval_fiberPolynomial {d : ℕ} (t : Fin 4 → (Fin 3 ↪ Fin d))
    (a : Fin 4 × Fin d → ℝ) :
    MvPolynomial.eval a (fiberPolynomial t) = (fiberSystem (fun r j => a (r,j)) t).det := by
  unfold fiberPolynomial
  rw [RingHom.map_det]
  congr 1
  ext ⟨r,s⟩ ⟨j,k⟩
  cases k using Fin.cases with
  | zero =>
    by_cases h : s = j <;> simp [fiberSystem, h, Matrix.map_apply]
  | succ k =>
    by_cases h : r = j <;> simp [fiberSystem, h, Matrix.map_apply]

/-- In a common fiber, all four triples of coefficients vanish if the block
system has nonzero determinant. -/
theorem fiberSystem_coeff_zero {d : ℕ} (A : Matrix (Fin 4) (Fin d) ℝ)
    (t : Fin 4 → (Fin 3 ↪ Fin d)) (hdet : (fiberSystem A t).det ≠ 0)
    (y : Fin 4 → ℝ) (v : Fin 4 → Fin 3 → ℝ)
    (h : ∀ i, (A.submatrix id (t i)).mulVec (v i) = y) :
    ∀ i k, v i k = 0 := by
  let w (j : Fin 4 × Fin 4) : ℝ := Fin.cases (y j.1) (v j.1) j.2
  have he : (fiberSystem A t).mulVec w = 0 := by
    funext ⟨i,r⟩
    rw [fiberSystem_apply]
    change -y r + (A.submatrix id (t i)).mulVec (v i) r = 0
    rw [h i, neg_add_cancel]
  have inj := Matrix.mulVec_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet))
  have hw : w = 0 := inj (he.trans (Matrix.mulVec_zero _).symm)
  intro i k
  exact congrFun hw (i,k.succ)

end SparsePartition
