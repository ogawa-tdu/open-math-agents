import HRSSymmetric
import HRSTrace

/-! Local analytic sheets give the required polynomial equations on the
punctured base even if their enumeration has monodromy. -/
noncomputable section
namespace OMA.HodgeStein
open OMA.HodgeLelong
open Set Filter
open scoped Topology
variable {n : ℕ}

theorem fiber_of_branches {K : Set (HomVec n)} {P : HomVec n →L[ℂ] Base}
    (k : ℕ) (f : Fin k → Base → HomVec n)
    (hf : ∀ᶠ b in 𝓝[≠] (0 : Base), ∃ g : Fin k → Base → HomVec n,
      (∀ i, AnalyticAt ℂ (g i) b) ∧
      ∀ᶠ x in 𝓝 b, ∃ e : Equiv.Perm (Fin k), ∀ j, f j x = g (e j) x)
    (im : ∀ᶠ b in 𝓝[≠] (0 : Base), K ∩ P ⁻¹' {b} = Set.range (fun i => f i b)) :
    FiberPolynomials K P := by
  classical
  let S : Base → Finset (HomVec n) := fun b => Finset.univ.image (fun j => f j b)
  refine ⟨Fintype.card (Fin k),S,?_,fun L => ?_⟩
  · filter_upwards [im] with b hb
    refine ⟨Finset.card_image_le.trans_eq (Finset.card_univ),fun z => ?_⟩
    change z ∈ S b ↔ z ∈ K ∩ P ⁻¹' {b}
    rw [hb]
    simp [S]
  · let F : Fin k → Base → ℂ := fun j => L ∘ f j
    refine ⟨branchCoefficient F,fun i => ?_,?_⟩
    · filter_upwards [hf] with b hb
      obtain ⟨g,hg,he⟩ := hb
      apply AnalyticAt.differentiableAt
      refine branchCoefficient_analytic F (g := fun j => L ∘ g j)
        (fun j => (L.analyticAt _).comp (hg j)) ?_ i
      filter_upwards [he] with x hx
      obtain ⟨e,eq⟩ := hx
      exact ⟨e,fun j => congrArg L (eq j)⟩
    · refine Eventually.of_forall fun b t => ?_
      rw [branchCoefficient_eval]
      simp [Finset.prod_eq_zero_iff,sub_eq_zero,F,S]

end OMA.HodgeStein
