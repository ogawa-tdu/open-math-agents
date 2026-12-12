import HodgeFermatResidueJacobian
import Mathlib.Data.Fintype.Powerset

/-! # Hilbert function of the actual Fermat Jacobian quotient -/

namespace OMA.FermatFourfold.Pham.Jacobian
open MvPolynomial
noncomputable section

abbrev Subsets (d : ℕ) := {s : Finset (Fin 6) // s.card = d}

private def expOf (s : Finset (Fin 6)) : Exponent :=
  Finsupp.equivFunOnFinite.symm fun i => if i ∈ s then 1 else 0

@[simp] private theorem expOf_support (s : Finset (Fin 6)) : (expOf s).support = s := by
  ext i
  by_cases hi : i ∈ s <;> simp [expOf, hi]

private theorem expOf_squarefree (s : Finset (Fin 6)) (i : Fin 6) : expOf s i ≤ 1 := by
  change (if i ∈ s then 1 else 0) ≤ 1
  split <;> decide

private theorem expOf_degree (s : Finset (Fin 6)) : (expOf s).degree = s.card := by
  rw [Finsupp.degree_eq_sum]
  simp [expOf]

private theorem expOf_squarefree_support {e : Exponent} (h : ∀ i, e i ≤ 1) :
    expOf e.support = e := by
  ext i
  change (if i ∈ e.support then 1 else 0) = e i
  by_cases hi : e i = 0 <;> simp [Finsupp.mem_support_iff, hi]
  have := h i
  omega

/-- The image of homogeneous degree `d` in the Jacobian quotient. -/
def gradedPiece (d : ℕ) : Submodule ℂ (Poly ⧸ ideal) :=
  (homogeneousSubmodule (Fin 6) ℂ d).map (Ideal.Quotient.mkₐ ℂ ideal).toLinearMap

private def representative {d : ℕ} (a : Subsets d → ℂ) : Poly :=
  ∑ s, monomial (expOf s.val) (a s)

private theorem representative_homogeneous {d : ℕ} (a : Subsets d → ℂ) :
    (representative a).IsHomogeneous d := by
  apply IsHomogeneous.sum
  intro s _
  exact isHomogeneous_monomial _ ((expOf_degree s.val).trans s.property)

private theorem coeff_representative {d : ℕ} (a : Subsets d → ℂ) (s : Subsets d) :
    coeff (expOf s.val) (representative a) = a s := by
  classical
  simp only [representative, coeff_sum, coeff_monomial]
  have h (t : Subsets d) : expOf t.val = expOf s.val ↔ t = s := by
    constructor
    · intro h
      exact Subtype.ext (by simpa only [expOf_support] using congrArg Finsupp.support h)
    · rintro rfl
      rfl
  simp [h]

private def toGraded (d : ℕ) : (Subsets d → ℂ) →ₗ[ℂ] gradedPiece d where
  toFun a := ⟨Ideal.Quotient.mk ideal (representative a),
    ⟨_, representative_homogeneous a, rfl⟩⟩
  map_add' a b := by
    apply Subtype.ext
    change Ideal.Quotient.mk ideal (representative (a + b)) = _
    simp [representative, Finset.sum_add_distrib]
  map_smul' c a := by
    apply Subtype.ext
    change Ideal.Quotient.mkₐ ℂ ideal (representative (c • a)) = _
    have h : representative (c • a) = c • representative a := by
      simp only [representative, Pi.smul_apply, Finset.smul_sum]
      exact Finset.sum_congr rfl fun s _ => (smul_monomial ..).symm
    rw [h, map_smul]
    rfl

private theorem toGraded_bijective (d : ℕ) : Function.Bijective (toGraded d) := by
  constructor
  · intro a b hab
    have he : Ideal.Quotient.mk ideal (representative a) =
        Ideal.Quotient.mk ideal (representative b) := congrArg Subtype.val hab
    funext s
    simpa only [coeff_representative] using
      (quotient_eq_iff ..).mp he (expOf s.val) (expOf_squarefree s.val)
  · rintro ⟨q, p, hp, rfl⟩
    change p.IsHomogeneous d at hp
    let a : Subsets d → ℂ := fun s => coeff (expOf s.val) p
    refine ⟨a, Subtype.ext ((quotient_eq_iff ..).mpr ?_)⟩
    intro e he
    by_cases hd : e.degree = d
    · let s : Subsets d := ⟨e.support, by
        rw [← expOf_degree, expOf_squarefree_support he, hd]⟩
      have hs : expOf s.val = e := expOf_squarefree_support he
      rw [← hs, coeff_representative]
    · exact ((representative_homogeneous a).coeff_eq_zero hd).trans (hp.coeff_eq_zero hd).symm

/-- The graded quotient in degree `d` has the squarefree degree-`d` monomials as a basis. -/
def gradedEquiv (d : ℕ) : (Subsets d → ℂ) ≃ₗ[ℂ] gradedPiece d :=
  LinearEquiv.ofBijective (toGraded d) (toGraded_bijective d)

theorem gradedPiece_finrank (d : ℕ) : Module.finrank ℂ (gradedPiece d) = Nat.choose 6 d := by
  rw [← (gradedEquiv d).finrank_eq, Module.finrank_pi, Fintype.card_finset_len]
  rfl

/-- The three admissible primitive middle residue pieces, of pole orders 2, 3 and 4. -/
theorem middle_residue_ranks :
    Module.finrank ℂ (gradedPiece 0) = 1 ∧
    Module.finrank ℂ (gradedPiece 3) = 20 ∧
    Module.finrank ℂ (gradedPiece 6) = 1 := by
  simp only [gradedPiece_finrank]
  decide

end
end OMA.FermatFourfold.Pham.Jacobian
