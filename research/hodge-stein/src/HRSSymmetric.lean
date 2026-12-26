import Mathlib

/-! Elementary symmetric coefficients are analytic under a local
analytic enumeration of the branches. The product is invariant under
relabeling and the degree stays fixed even at repeated values. -/

noncomputable section
namespace OMA.HodgeStein
open Polynomial Filter
open scoped Topology

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {b : E} (f : ι → E → ℂ) (h : ∀ i, AnalyticAt ℂ (f i) b)

include h in
theorem branch_coeff (s : Finset ι) (k : ℕ) :
    AnalyticAt ℂ (fun x => (∏ j ∈ s, (X - C (f j x))).coeff k) b := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty =>
    simp only [Finset.prod_empty]
    exact analyticAt_const
  | @insert j s hj ih =>
    simp only [Finset.prod_insert hj,sub_mul,coeff_sub,coeff_C_mul]
    cases k with
    | zero =>
      simp only [coeff_X_mul_zero]
      exact analyticAt_const.sub ((h j).mul (ih 0))
    | succ k =>
      simp only [coeff_X_mul]
      exact (ih k).sub ((h j).mul (ih (k+1)))

variable [Fintype ι]

def branchCoefficient (i : Fin (Fintype.card ι + 1)) (x : E) : ℂ :=
  (∏ j, (X - C (f j x))).coeff i.val

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
theorem branchCoefficient_eval (x : E) (t : ℂ) :
    (∑ i, branchCoefficient f i x * t ^ i.val) = ∏ j, (t - f j x) := by
  let P := ∏ j, (X - C (f j x))
  have hP : P.natDegree = Fintype.card ι := by
    simp [P,natDegree_finsetProd_X_sub_C_eq_card]
  have e := eval_eq_sum_range (p := P) t
  rw [hP,← Fin.sum_univ_eq_sum_range] at e
  refine e.symm.trans ?_
  simp [P,eval_prod]

theorem branchCoefficient_analytic {g : ι → E → ℂ} (hg : ∀ i, AnalyticAt ℂ (g i) b)
    (he : ∀ᶠ x in 𝓝 b, ∃ e : Equiv.Perm ι, ∀ j, f j x = g (e j) x)
    (i : Fin (Fintype.card ι + 1)) : AnalyticAt ℂ (branchCoefficient f i) b := by
  have h : AnalyticAt ℂ (branchCoefficient g i) b := branch_coeff g hg Finset.univ i.val
  apply h.congr
  filter_upwards [he] with x hx
  obtain ⟨e,eq⟩ := hx
  unfold branchCoefficient
  simp only [eq]
  rw [Equiv.prod_comp e (fun j => X - C (g j x))]

include h in
theorem branch_coefficients :
    ∃ a : Fin (Fintype.card ι + 1) → E → ℂ, (∀ i, AnalyticAt ℂ (a i) b) ∧
      ∀ x t, (∑ i, a i x * t ^ i.val) = ∏ j, (t - f j x) :=
  ⟨branchCoefficient f,fun i => branch_coeff f h Finset.univ i.val,branchCoefficient_eval f⟩

end OMA.HodgeStein
