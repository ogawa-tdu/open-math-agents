import HodgeSmoothStokesPullback
import Mathlib.Geometry.Manifold.SmoothApprox

/-! Smooth uniform approximation of an arbitrary continuous singular simplex
in the official barycentric coordinates. -/
namespace OMA.SmoothRelativeApprox
open OMA.S_wp_hodge_conjecture
noncomputable section

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
private abbrev W (n : ℕ) := Fin (n+1) → ℝ
private def total (x : W n) := ∑ j, max (x j) 0
private def missing (x : W n) := max (1 - total x) 0

private theorem total_cont : Continuous (total (n := n)) := by unfold total; fun_prop
private theorem missing_cont : Continuous (missing (n := n)) :=
  (continuous_const.sub total_cont).max continuous_const
private theorem pos (x : W n) : 0 < total x + missing x := by
  have := le_max_left (1-total x) 0
  unfold missing
  linarith

private def retract (x : W n) : BarySimplex n :=
  ⟨fun j => (max (x j) 0 + (if j = 0 then missing x else 0)) /
    (total x + missing x),by
    constructor
    · intro j
      apply div_nonneg _ (pos x).le
      apply add_nonneg (le_max_right _ _)
      split <;> simp [missing]
    · rw [← Finset.sum_div,Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true]
      exact div_self (pos x).ne'⟩

private theorem retract_cont : Continuous (retract (n := n)) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro j
  apply Continuous.div _ (total_cont.add missing_cont) (fun x => (pos x).ne')
  apply Continuous.add ((continuous_apply j).max continuous_const)
  by_cases h : j = 0 <;> simp [h,missing_cont,continuous_const]

private theorem retract_self (x : BarySimplex n) : retract x.val = x := by
  have h₁ : total x.val = 1 := by simpa [total,fun j => max_eq_left (x.property.1 j)] using x.property.2
  have h₀ : missing x.val = 0 := by simp [missing,h₁]
  apply Subtype.ext
  ext j
  simp [retract,h₀,h₁,max_eq_left (x.property.1 j)]

/-- Arbitrarily close smooth maps on all barycentric weight vectors. -/
theorem ambient_approx (s : Simplex n E) {δ : ℝ} (hδ : 0 < δ) :
    ∃ f : W n → E, (∀ r : ℕ, ContDiff ℝ r f) ∧ ∀ x : BarySimplex n, ‖f x.val - s x‖ ≤ δ := by
  obtain ⟨f,hf,he,_⟩ := (s.continuous.comp retract_cont).exists_contDiff_approx ⊤
    (ε := fun _ => δ) continuous_const (fun _ => hδ)
  refine ⟨f,fun r => hf.of_le (by exact_mod_cast (le_top : (r : ℕ∞) ≤ ⊤)),fun x => ?_⟩
  simpa [Function.comp_apply,retract_self,dist_eq_norm] using (he x.val).le

end
end OMA.SmoothRelativeApprox
