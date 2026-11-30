import HodgeCellularSingular
import HodgeIntegralChains
import Mathlib.Algebra.Homology.ShortComplex.Ab

namespace OMA.IntegralSingular
open OMA.S_wp_hodge_conjecture OMA.SingularComparison CategoryTheory CategoryTheory.Limits
open OMA.IntegralChains
open scoped Simplicial
noncomputable section

abbrev Zcoeff := AddCommGrpCat.of (ULift.{0} ℤ)
abbrev standardZ (T : Type) [TopologicalSpace T] := (sing T).chainComplex Zcoeff

private def singleMap {ι : Type} (i : ι) : Zcoeff ⟶ AddCommGrpCat.of (ι →₀ ℤ) :=
  AddCommGrpCat.ofHom ((Finsupp.lsingle i (R := ℤ) (M := ℤ)).toAddMonoidHom.comp
    (AddEquiv.ulift : ULift ℤ ≃+ ℤ).toAddMonoidHom)

private def zCofan (ι : Type) : Cofan (fun _ : ι => Zcoeff) :=
  Cofan.mk (AddCommGrpCat.of (ι →₀ ℤ)) singleMap

private def zColimit (ι : Type) : IsColimit (zCofan ι) where
  desc s := by
    let f (i : ι) : ℤ →ₗ[ℤ] s.pt :=
      ((s.ι.app ⟨i⟩).hom.comp (AddEquiv.ulift : ULift ℤ ≃+ ℤ).symm.toAddMonoidHom).toIntLinearMap
    exact AddCommGrpCat.ofHom (Finsupp.lsum ℤ f).toAddMonoidHom
  fac s i := by
    apply AddCommGrpCat.hom_ext
    ext q
    change (Finsupp.lsum ℤ _ (Finsupp.single i.as q.down)) = _
    simp
    rfl
  uniq s f h := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro c
    induction c using Finsupp.induction_linear with
    | zero => exact (map_zero f.hom).trans (map_zero _).symm
    | add a b ha hb =>
      exact (map_add f.hom a b).trans ((congrArg₂ (·+·) ha hb).trans (map_add _ a b).symm)
    | single i q =>
      have e := congrArg (fun k : Zcoeff ⟶ s.pt => k (ULift.up q)) (h ⟨i⟩)
      change f.hom (Finsupp.single i q) = (Finsupp.lsum ℤ _) (Finsupp.single i q)
      rw [Finsupp.lsum_single]
      exact e

variable (T : Type) [TopologicalSpace T]

def zFreeIso (n : ℕ) : AddCommGrpCat.of ((sing T) _⦋n⦌ →₀ ℤ) ≅ (standardZ T).X n :=
  (zColimit _).coconePointUniqueUpToIso ((sing T).isColimitChainComplexXCofan Zcoeff n)

theorem zFreeIso_single (n : ℕ) (s : (sing T) _⦋n⦌) (q : ℤ) :
    (zFreeIso T n).hom (Finsupp.single s q) = (sing T).ιChainComplex (R := Zcoeff) s (ULift.up q) := by
  exact congrArg (fun f : Zcoeff ⟶ (standardZ T).X n => f (ULift.up q))
    ((zColimit _).comp_coconePointUniqueUpToIso_hom ((sing T).isColimitChainComplexXCofan Zcoeff n)
      (Discrete.mk s))

def chainEquivZ (n : ℕ) : (Simplex n T →₀ ℤ) ≃+ ((standardZ T).X n) :=
  (Finsupp.domLCongr (R := ℤ) (M := ℤ) (simplexEquiv T n).symm).toAddEquiv.trans
    (zFreeIso T n).addCommGroupIsoToAddEquiv

theorem chainEquivZ_single (n : ℕ) (s : Simplex n T) (q : ℤ) :
    chainEquivZ T n (Finsupp.single s q) =
      (sing T).ιChainComplex (R := Zcoeff) ((simplexEquiv T n).symm s) (ULift.up q) := by
  change (zFreeIso T n).hom ((Finsupp.domLCongr (R := ℤ) (M := ℤ)
    (simplexEquiv T n).symm) (Finsupp.single s q)) = _
  rw [Finsupp.domLCongr_single,zFreeIso_single]

theorem chainEquivZ_boundary (n : ℕ) (c : ZChain (n+1) T) :
    chainEquivZ T n (zBoundary n c) = (standardZ T).d (n+1) n (chainEquivZ T (n+1) c) := by
  classical
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add,ha,hb]
  | single s q =>
    rw [zBoundary_single,map_sum,chainEquivZ_single]
    simp only [chainEquivZ_single]
    let ev : (Zcoeff ⟶ (standardZ T).X n) →+ (standardZ T).X n :=
      (AddMonoidHom.eval (ULift.up q)).comp AddCommGrpCat.homAddEquiv.toAddMonoidHom
    have h := congrArg ev ((sing T).ιChainComplex_d Zcoeff ((simplexEquiv T _).symm s))
    refine Eq.trans ?_ h.symm
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hf : (simplexEquiv T n).symm (simplexFace s i) =
        (sing T).δ i ((simplexEquiv T _).symm s) := by
      apply (simplexEquiv T n).injective
      simp [simplexEquiv_face]
    rw [hf,map_zsmul]
    let inc := ((sing T).ιChainComplex (R := Zcoeff) ((sing T).δ i ((simplexEquiv T _).symm s))).hom
    change inc (ULift.up (q * (-1)^i.val)) = ((-1:ℤ)^i.val) • inc (ULift.up q)
    rw [← map_zsmul]
    apply congrArg inc
    apply ULift.ext
    change q * (-1)^i.val = ((-1:ℤ)^i.val) • q
    simp [mul_comm]

abbrev degreeFourZ := (standardZ T).sc' 5 4 3

def cycleEquivZ : cycles4 T ≃+ (degreeFourZ T).g.hom.ker where
  toFun c := ⟨chainEquivZ T 4 c.val, by
    change (standardZ T).d 4 3 (chainEquivZ T 4 c.val) = 0
    rw [← chainEquivZ_boundary,(show zBoundary 3 c.val = 0 from c.property),map_zero]⟩
  invFun c := ⟨(chainEquivZ T 4).symm c.val, by
    apply (chainEquivZ T 3).injective
    rw [chainEquivZ_boundary,map_zero]
    exact (congrArg (fun a => (standardZ T).d 4 3 a)
      ((chainEquivZ T 4).apply_symm_apply c.val)).trans c.property⟩
  left_inv c := Subtype.ext ((chainEquivZ T 4).symm_apply_apply _)
  right_inv c := Subtype.ext ((chainEquivZ T 4).apply_symm_apply _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

private theorem boundaries_correspond :
    Submodule.map (cycleEquivZ T).toIntLinearEquiv.toLinearMap (LinearMap.range (intBoundary4 T)) =
      (degreeFourZ T).abToCycles.range.toIntSubmodule := by
  ext z
  constructor
  · rintro ⟨_,⟨b,rfl⟩,rfl⟩
    exact ⟨chainEquivZ T 5 b,Subtype.ext (chainEquivZ_boundary T 4 b).symm⟩
  · rintro ⟨b,rfl⟩
    refine ⟨intBoundary4 T ((chainEquivZ T 5).symm b),⟨_,rfl⟩,Subtype.ext ?_⟩
    change chainEquivZ T 4 (zBoundary 4 ((chainEquivZ T 5).symm b)) = _
    rw [chainEquivZ_boundary]
    exact congrArg (fun a => (standardZ T).d 5 4 a) ((chainEquivZ T 5).apply_symm_apply b)

/-- Integral cycles modulo integral boundaries agree with the coefficient object
used by the usual integral cellular-to-singular comparison theorem. -/
def integralHomologyEquiv : intH4 T ≃+ (standardZ T).homology 4 :=
  (Submodule.Quotient.equiv _ _ (cycleEquivZ T).toIntLinearEquiv (boundaries_correspond T)).toAddEquiv.trans
    (((standardZ T).homologyIsoSc' 5 4 3 (by simp) (by simp) ≪≫
      (degreeFourZ T).abHomologyIso).symm.addCommGroupIsoToAddEquiv)

end
end OMA.IntegralSingular
