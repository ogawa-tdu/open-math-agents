import Mathlib

/-! The diagonal of a multilinear form is a homogeneous polynomial,
including degree zero. -/
noncomputable section
namespace OMA.HodgeLelong
open MvPolynomial

theorem homogeneous_multilinear {n k : ℕ}
    (A : ContinuousMultilinearMap ℂ (fun _ : Fin k => Fin (n+1) → ℂ) ℂ) :
    ∃ P : MvPolynomial (Fin (n+1)) ℂ, P.IsHomogeneous k ∧
      ∀ z, MvPolynomial.eval z P = A (fun _ => z) := by
  let b (i : Fin (n+1)) : Fin (n+1) → ℂ := Pi.single i 1
  refine ⟨∑ r : Fin k → Fin (n+1),
    C (A (fun i => b (r i))) * ∏ i, X (r i),?_,?_⟩
  · apply IsHomogeneous.sum
    intro r _
    apply IsHomogeneous.C_mul
    simpa using IsHomogeneous.prod Finset.univ (fun i => X (r i)) (fun _ => 1)
      (fun i _ => isHomogeneous_X ℂ (r i))
  · intro z
    have h : (fun _ : Fin k => ∑ j, z j • b j) = fun _ => z := by
      funext i j
      simp [b,Finset.sum_apply,Pi.single_apply]
    have he := A.toMultilinearMap.map_sum (α := fun _ => Fin (n+1))
      (fun _ j => z j • b j)
    rw [h] at he
    refine Eq.trans ?_ he.symm
    rw [map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_mul,map_prod,eval_C,A.toMultilinearMap.map_smul_univ
      (fun i => z (r i)) (fun i => b (r i)),smul_eq_mul,mul_comm]
    simp

end OMA.HodgeLelong
