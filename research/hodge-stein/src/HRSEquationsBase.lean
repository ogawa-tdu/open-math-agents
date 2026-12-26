import Mathlib

/-! Extract finitely many equations from an arbitrary family, preserving
membership in the family, hence a common homogeneous degree if specified. -/
noncomputable section
namespace OMA.HodgeStein
open MvPolynomial Set

variable {ι : Type} {d : ℕ}

theorem vanishes_vertex {P : MvPolynomial ι ℂ} (hP : P.IsHomogeneous d) (hd : 0 < d) :
    eval (0 : ι → ℂ) P = 0 := by
  rw [eval_zero]
  change coeff 0 P = 0
  exact hP.coeff_eq_zero (by simpa using hd.ne)

theorem finite_equations [Fintype ι] (S : Set (MvPolynomial ι ℂ)) :
    ∃ (m : ℕ) (P : Fin m → MvPolynomial ι ℂ), (∀ i, P i ∈ S) ∧
      ∀ z : ι → ℂ, (∀ Q ∈ S, eval z Q = 0) ↔ ∀ i, eval z (P i) = 0 := by
  classical
  obtain ⟨F,sub,h⟩ := (Submodule.fg_span_iff_fg_span_finset_subset S).mp
    (Ideal.fg_of_isNoetherianRing (Ideal.span S))
  change Ideal.span S = Ideal.span (F : Set (MvPolynomial ι ℂ)) at h
  let e := (Fintype.equivFin (↥F)).symm
  refine ⟨_,fun i => (e i).val,fun i => sub (e i).property,fun z => ?_⟩
  constructor
  · exact fun hz i => hz _ (sub (e i).property)
  · intro hz Q hQ
    have H : Ideal.span S ≤ RingHom.ker (eval z) := by
      rw [h]
      refine Ideal.span_le.mpr ?_
      intro R hR
      obtain ⟨i,hi⟩ := e.surjective ⟨R,hR⟩
      have he : eval z (e i).val = 0 := hz i
      rw [hi] at he
      exact he
    exact H (Ideal.subset_span hQ)

end OMA.HodgeStein
