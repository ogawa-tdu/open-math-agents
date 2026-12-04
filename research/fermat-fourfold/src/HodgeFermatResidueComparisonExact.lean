import HodgeFermatResidueClosed
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Analysis.Normed.Module.Alternating.Uncurry.Fin

/-! # Affine transgression for a change of transverse direction

On the affine Fermat fibre, write the transverse vector as the Euler
vector plus a tangent vector. Cramer's rule computes the change of the
normal residue on tangent frames, including frames of deficient rank.
-/
namespace OMA.FermatFourfold.Pham.AffineTransgression
noncomputable section
set_option maxRecDepth 4096

abbrev V := Fin 5 → ℂ
abbrev Tangents := Fin 4 → V

def pair (b x : V) := ∑ i, b i * x i
def frameDet (x : V) (v : Tangents) := Matrix.det (Matrix.vecCons x v)

private theorem cramer_sum (m : Matrix (Fin 5) (Fin 5) ℂ) (b x : V) :
    ∑ i, pair b (m i) * (m.updateRow i x).det = pair b x * m.det := by
  have h (j : Fin 5) : ∑ i, m i j * (m.updateRow i x).det = m.det * x j := by
    have he := congrFun (Matrix.mulVec_cramer m.transpose x) j
    simpa only [Matrix.mulVec,dotProduct,Matrix.transpose_apply,Matrix.cramer_transpose_apply,
      Matrix.det_transpose,Pi.smul_apply,smul_eq_mul] using he
  unfold pair
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [show (∑ i, b j * m i j * (m.updateRow i x).det) =
      b j * ∑ i, m i j * (m.updateRow i x).det by simp only [Finset.mul_sum,mul_assoc],h j]
  ring

private theorem one_transverse_row (m : Matrix (Fin 5) (Fin 5) ℂ) (b x : V) (j : Fin 5)
    (hj : pair b (m j) = 1) (h : ∀ i, i ≠ j → pair b (m i) = 0) :
    (m.updateRow j x).det = pair b x * m.det := by
  have he := cramer_sum m b x
  rwa [Finset.sum_eq_single j (fun i _ hij => by rw [h i hij,zero_mul])
    (fun hj => (hj (Finset.mem_univ _)).elim),hj,one_mul] at he

private theorem head_eq (y x : V) (v : Tangents) :
    Matrix.updateRow (Matrix.vecCons y v : Matrix (Fin 5) (Fin 5) ℂ) 0 x = Matrix.vecCons x v := by
  funext i
  cases i using Fin.cases with
  | zero => exact Matrix.updateRow_self
  | succ i => exact Matrix.updateRow_ne (Fin.succ_ne_zero i)

private theorem tail_eq (y x : V) (v : Tangents) (j : Fin 4) :
    Matrix.updateRow (Matrix.vecCons y v : Matrix (Fin 5) (Fin 5) ℂ) j.succ x =
      Matrix.vecCons y (Function.update v j x) := by
  funext i
  cases i using Fin.cases with
  | zero => exact Matrix.updateRow_ne (Fin.succ_ne_zero j).symm
  | succ i =>
    change Function.update (Matrix.vecCons y v) j.succ x i.succ = Function.update v j x i
    by_cases hi : i = j <;> simp [hi]

private theorem head_swap (m : Matrix (Fin 5) (Fin 5) ℂ) (x : V) (j : Fin 4) :
    ((m.updateRow 0 x).updateRow j.succ (m 0)).det = -(m.updateRow j.succ x).det := by
  have he : (m.updateRow 0 x).updateRow j.succ (m 0) =
      ((m.updateRow j.succ x) ∘ Equiv.swap 0 j.succ) := by
    funext i
    change _ = (m.updateRow j.succ x) (Equiv.swap 0 j.succ i)
    by_cases h₀ : i = 0
    · subst i
      simp only [Matrix.updateRow_ne (Fin.succ_ne_zero j).symm,Matrix.updateRow_self,
        Equiv.swap_apply_left]
    by_cases hj : i = j.succ
    · subst i
      simp only [Matrix.updateRow_self,Equiv.swap_apply_right,
        Matrix.updateRow_ne (Fin.succ_ne_zero j).symm]
    simp only [Equiv.swap_apply_of_ne_of_ne h₀ hj,
      Matrix.updateRow_ne hj,Matrix.updateRow_ne h₀]
  rw [he]
  exact (Matrix.detRowAlternating : V [⋀^Fin 5]→ₗ[ℂ] ℂ).map_swap _ (Fin.succ_ne_zero j).symm

theorem frame_normal (b y u : V) (v : Tangents)
    (hy : pair b y = 1) (hv : ∀ i, pair b (v i) = 0) :
    frameDet u v = pair b u * frameDet y v := by
  let m : Matrix (Fin 5) (Fin 5) ℂ := Matrix.vecCons y v
  have he := one_transverse_row m b u 0 (show pair b (m 0) = 1 from hy) (fun i hi => by
    cases i using Fin.cases with
    | zero => exact (hi rfl).elim
    | succ j => exact hv j)
  simpa only [m,head_eq,frameDet] using he

private theorem update_normal (b y u : V) (v : Tangents)
    (hy : pair b y = 1) (hu : pair b u = 0) (hv : ∀ i, pair b (v i) = 0)
    (j : Fin 4) (x : V) :
    frameDet u (Function.update v j x) = -pair b x * frameDet y (Function.update v j u) := by
  let m : Matrix (Fin 5) (Fin 5) ℂ := Matrix.vecCons y v
  let a := (m.updateRow 0 u).updateRow j.succ y
  have hj : pair b (a j.succ) = 1 := by simpa [a] using hy
  have ho (i : Fin 5) (hi : i ≠ j.succ) : pair b (a i) = 0 := by
    cases i using Fin.cases with
    | zero => simpa only [a,Matrix.updateRow_ne (Fin.succ_ne_zero j).symm,Matrix.updateRow_self] using hu
    | succ k =>
      change pair b ((m.updateRow 0 u).updateRow j.succ y k.succ) = 0
      rw [Matrix.updateRow_ne hi,Matrix.updateRow_ne (Fin.succ_ne_zero k)]
      exact hv k
  have he := one_transverse_row a b x j.succ hj ho
  have hdet : a.det = -(m.updateRow j.succ u).det := head_swap m u j
  rw [hdet] at he
  simp only [a,m,head_eq,tail_eq,Function.update_idem,mul_neg] at he
  simpa only [frameDet,neg_mul] using he

private theorem contraction_trace (b u y : V) (v : Tangents) :
    pair b y * frameDet u v + ∑ j, pair b (v j) * frameDet y (Function.update v j u) =
      pair b u * frameDet y v := by
  have he := cramer_sum (Matrix.vecCons y v) b u
  simpa only [Fin.sum_univ_succ,head_eq,tail_eq,Matrix.cons_val_zero,Matrix.cons_val_succ,frameDet] using he

/-- Differentiating the tangency of `u` gives the displayed condition on
`du`. The correction from these differentiated tangents is exactly the
quadratic variation of the defining equation. -/
theorem normal_update_sum (b c y u : V) (v du : Tangents)
    (hy : pair b y = 1) (hu : pair b u = 0) (hv : ∀ i, pair b (v i) = 0)
    (hd : ∀ i, pair b (du i) = -2 * pair c (v i)) :
    ∑ i, frameDet u (Function.update v i (du i)) = 2 * pair c u * frameDet y v := by
  have hzero : frameDet u v = 0 := by rw [frame_normal b y u v hy hv,hu,zero_mul]
  have ht := contraction_trace c u y v
  rw [hzero,mul_zero,zero_add] at ht
  simp_rw [update_normal b y u v hy hu hv,hd]
  trans 2 * ∑ i, pair c (v i) * frameDet y (Function.update v i u)
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [ht]
  ring

end
end OMA.FermatFourfold.Pham.AffineTransgression
