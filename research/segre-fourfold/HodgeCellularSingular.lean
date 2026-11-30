import HodgeSegreBridge
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Category.ModuleCat.Abelian

namespace OMA.SingularComparison
open CategoryTheory CategoryTheory.Limits
open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles
open scoped Simplicial
noncomputable section

variable (T : Type) [TopologicalSpace T]

abbrev sing := TopCat.toSSet.obj (TopCat.of T)
abbrev coeff := ModuleCat.of ℚ ℚ
abbrev standard := (sing T).chainComplex coeff

noncomputable def simplexEquiv (n : ℕ) : (sing T) _⦋n⦌ ≃ Simplex n T :=
  TopCat.toSSetObjEquiv _ _

theorem simplexEquiv_face (n : ℕ) (s : (sing T) _⦋n+1⦌) (i : Fin (n+2)) :
    simplexEquiv T n ((sing T).δ i s) = simplexFace (simplexEquiv T (n+1) s) i := by
  rfl

noncomputable def freeIso (n : ℕ) :
    ModuleCat.of ℚ ((sing T) _⦋n⦌ →₀ ℚ) ≅ (standard T).X n :=
  (ModuleCat.finsuppCoconeIsColimit ℚ ℚ ((sing T) _⦋n⦌)).coconePointUniqueUpToIso
    ((sing T).isColimitChainComplexXCofan coeff n)

theorem freeIso_single (n : ℕ) (s : (sing T) _⦋n⦌) (q : ℚ) :
    (freeIso T n).hom (Finsupp.single s q) = (sing T).ιChainComplex (R := coeff) s q := by
  have h := (ModuleCat.finsuppCoconeIsColimit ℚ ℚ ((sing T) _⦋n⦌)).comp_coconePointUniqueUpToIso_hom
    ((sing T).isColimitChainComplexXCofan coeff n) (Discrete.mk s)
  exact congrArg (fun f : coeff ⟶ (standard T).X n => f q) h

noncomputable def chainEquiv (n : ℕ) : Chain n T ≃ₗ[ℚ] ((standard T).X n) :=
  (Finsupp.domLCongr (R := ℚ) (M := ℚ) (simplexEquiv T n).symm).trans
    (freeIso T n).toLinearEquiv

theorem chainEquiv_single (n : ℕ) (s : Simplex n T) (q : ℚ) :
    chainEquiv T n (Finsupp.single s q) =
      (sing T).ιChainComplex (R := coeff) ((simplexEquiv T n).symm s) q := by
  simp only [chainEquiv, LinearEquiv.trans_apply, Finsupp.domLCongr_single]
  exact freeIso_single T n ((simplexEquiv T n).symm s) q

theorem chainEquiv_boundary (n : ℕ) (c : Chain (n+1) T) :
    chainEquiv T n (boundary n c) = (standard T).d (n+1) n (chainEquiv T (n+1) c) := by
  classical
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single s q =>
    rw [boundary_single, map_sum, chainEquiv_single]
    have h := congrArg (fun f : coeff ⟶ (standard T).X n => f q)
      ((sing T).ιChainComplex_d coeff ((simplexEquiv T (n+1)).symm s))
    refine Eq.trans ?_ h.symm
    simp only [chainEquiv_single]
    change _ = (∑ i : Fin (n+2), ((-1 : ℤ)^i.val) •
      (sing T).ιChainComplex (R := coeff) ((sing T).δ i ((simplexEquiv T _).symm s))).hom q
    rw [ModuleCat.hom_sum, LinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    have hf : (simplexEquiv T n).symm (simplexFace s i) =
        (sing T).δ i ((simplexEquiv T _).symm s) := by
      apply (simplexEquiv T n).injective
      simp [simplexEquiv_face]
    rw [hf, ModuleCat.hom_zsmul, LinearMap.smul_apply, ← Int.cast_smul_eq_zsmul ℚ]
    simp only [Int.cast_pow, Int.cast_neg, Int.cast_one]
    rw [mul_comm, ← smul_eq_mul, map_smul]

abbrev degreeFour := (standard T).sc' 5 4 3

def cycleEquiv :
    fourCycles (Set.univ : Set T) ≃ₗ[ℚ] LinearMap.ker (degreeFour T).g.hom where
  toFun c := ⟨chainEquiv T 4 c.val, by
    change (standard T).d 4 3 (chainEquiv T 4 c.val) = 0
    rw [← chainEquiv_boundary, (show boundary 3 c.val = 0 from c.property.2), map_zero]⟩
  invFun c := ⟨(chainEquiv T 4).symm c.val, fun _ _ _ => Set.mem_univ _, by
    apply (chainEquiv T 3).injective
    rw [chainEquiv_boundary, map_zero]
    exact (congrArg (fun a => (standard T).d 4 3 a)
      ((chainEquiv T 4).apply_symm_apply c.val)).trans c.property⟩
  left_inv c := Subtype.ext ((chainEquiv T 4).symm_apply_apply _)
  right_inv c := Subtype.ext ((chainEquiv T 4).apply_symm_apply _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

theorem cycleEquiv_boundaries :
    Submodule.map (cycleEquiv T).toLinearMap (fourBoundaries (Set.univ : Set T)) =
      LinearMap.range (degreeFour T).moduleCatToCycles := by
  ext z
  constructor
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨b, _, hb⟩ := (mem_fourBoundaries c).mp hc
    refine ⟨chainEquiv T 5 b, Subtype.ext ?_⟩
    exact (chainEquiv_boundary T 4 b).symm.trans (congrArg (chainEquiv T 4) hb)
  · rintro ⟨b, rfl⟩
    let c := (boundaryToFourCycles (Set.univ : Set T))
      ⟨(chainEquiv T 5).symm b, fun _ _ _ => Set.mem_univ _⟩
    refine ⟨c, ⟨_, rfl⟩, Subtype.ext ?_⟩
    change chainEquiv T 4 (boundary 4 ((chainEquiv T 5).symm b)) = _
    rw [chainEquiv_boundary]
    exact congrArg (fun a => (standard T).d 5 4 a) ((chainEquiv T 5).apply_symm_apply b)

/-- The fourth homology of the supported chains in the problem agrees with
Mathlib's rational singular homology of the carrier with its subspace topology. -/
def supportedHomologyEquiv {E : Type} [TopologicalSpace E] (X : Set E) :
    FourHomology X ≃ₗ[ℚ] (standard X).homology 4 :=
  (fourHomologyOfHomeomorph (X := X) (Y := (Set.univ : Set X)) (Homeomorph.Set.univ X).symm).trans
    ((Submodule.Quotient.equiv _ _ (cycleEquiv X) (cycleEquiv_boundaries X)).trans
      (((standard X).homologyIsoSc' 5 4 3 (by simp) (by simp) ≪≫
        (degreeFour X).moduleCatHomologyIso).symm.toLinearEquiv))

end
end OMA.SingularComparison
