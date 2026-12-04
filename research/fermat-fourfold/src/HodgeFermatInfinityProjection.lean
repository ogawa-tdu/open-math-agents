import HodgeFermatPhamChart
import HodgeFermatPlaneIntersectionConstruction
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! The cyclic projection of the Fermat fourfold to projective four-space,
obtained by forgetting its last coordinate. Its pushforward on the official
fourth homology detects exactly the ambient degree. -/

namespace OMA.FermatFourfold.Pham.Infinity

open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles OMA.SegreGeometry
open OMA.ProjectorCells OMA.ProjectiveCW OMA.SegreAllDegrees
open Topology
noncomputable section

def firstFive (u : Fin 6 → ℂ) (i : Fin 5) := u i.castSucc

theorem firstFive_ne (u : Fin 6 → ℂ) (hu : u ≠ 0) (hp : projPt u ∈ cubic) :
    firstFive u ≠ 0 := by
  obtain ⟨w,hw,he,hF⟩ := hp
  obtain ⟨a,ha⟩ := scalar_multiple_of_projPt_eq hw he.symm
  have h : ∑ i, u i^3 = 0 := by
    rw [ha]
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, hF, mul_zero]
  intro hz
  have e (i : Fin 5) : u i.castSucc = 0 := congrFun hz i
  rw [Fin.sum_univ_castSucc] at h
  simp only [e, zero_pow (by decide : 3 ≠ 0), Finset.sum_const_zero, zero_add] at h
  apply hu
  funext i
  induction i using Fin.lastCases with
  | last => exact (pow_eq_zero_iff (by decide : 3 ≠ 0)).mp h
  | cast i => exact e i

private def projectionFamily : C(Unit × cubic, points 4) :=
  PlaneLocalClass.induced cubic_subset_projective (fun _ u => firstFive u)
    (continuous_pi fun i => (continuous_apply i.castSucc).comp continuous_snd)
    (fun _ _ _ => rfl) (fun _ => firstFive_ne)

def projection : C(cubic, points 4) :=
  projectionFamily.comp ((ContinuousMap.const _ ()).prodMk (ContinuousMap.id _))

theorem projection_rep (x : cubic) (u : Fin 6 → ℂ) (hu : u ≠ 0) (he : projPt u = x.val) :
    (projection x).val = projPt (firstFive u) := by
  change (projectionFamily ((),x)).val = _
  unfold projectionFamily
  apply PlaneLocalClass.induced_rep <;> assumption

theorem projection_surjective : Function.Surjective projection := by
  intro y
  obtain ⟨v,hv,he⟩ := y.property
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (-∑ i, v i ^ 3) (by decide : 0 < 3)
  let u : Fin 6 → ℂ := Fin.snoc v a
  have hcut : firstFive u = v := by funext i; simp only [firstFive,u,Fin.snoc_castSucc]
  have hu : u ≠ 0 := fun hz => hv (hcut.symm.trans (congrArg firstFive hz))
  have hF : ∑ i, u i^3 = 0 := by
    rw [Fin.sum_univ_castSucc]
    simp only [u, Fin.snoc_castSucc, Fin.snoc_last, ha, add_neg_cancel]
  let x : cubic := ⟨projPt u, u, hu, rfl, hF⟩
  exact ⟨x, Subtype.ext ((projection_rep x u hu rfl).trans ((congrArg projPt hcut).trans he))⟩

private def padFamily : C(Unit × points 4, points 5) :=
  PlaneLocalClass.induced Set.Subset.rfl (fun _ (v : Fin 5 → ℂ) => Fin.snoc v (0 : ℂ)) (by
    apply continuous_pi
    intro i
    induction i using Fin.lastCases with
    | last => simp only [Fin.snoc_last]; exact continuous_const
    | cast i => simp only [Fin.snoc_castSucc]; exact (continuous_apply i).comp continuous_snd)
    (by intro t a v; funext i; induction i using Fin.lastCases <;>
        simp only [Pi.smul_apply, Fin.snoc_last, Fin.snoc_castSucc, smul_zero])
    (by intro t v hv _ hz; apply hv; funext i; simpa using congrFun hz i.castSucc)

def equator : C(points 4, points 5) :=
  padFamily.comp ((ContinuousMap.const _ ()).prodMk (ContinuousMap.id _))

theorem equator_rep (y : points 4) (v : Fin 5 → ℂ) (hv : v ≠ 0) (he : projPt v = y.val) :
    (equator y).val = projPt (Fin.snoc v (0 : ℂ)) := by
  change (padFamily ((),y)).val = _
  unfold padFamily
  apply PlaneLocalClass.induced_rep <;> assumption

private def shrinkVector (t : unitInterval) (u : Fin 6 → ℂ) : Fin 6 → ℂ :=
  Fin.snoc (firstFive u) ((1 - ((t : ℝ) : ℂ)) * u (Fin.last 5))

private def shrink : C(unitInterval × cubic, points 5) :=
  PlaneLocalClass.induced cubic_subset_projective shrinkVector (by
    apply continuous_pi
    intro i
    induction i using Fin.lastCases with
    | last => simp only [shrinkVector, Fin.snoc_last]; fun_prop
    | cast i => simp only [shrinkVector,Fin.snoc_castSucc,firstFive]; fun_prop)
    (by intro t a v; funext i; induction i using Fin.lastCases <;>
        simp only [shrinkVector,Fin.snoc_castSucc,Fin.snoc_last,firstFive,Pi.smul_apply,smul_eq_mul]
        ring)
    (by intro t v hv hp hz; apply firstFive_ne v hv hp; funext i
        simpa [shrinkVector] using congrFun hz i.castSucc)

def projectionHomotopy : (ContinuousMap.inclusion cubic_subset_projective).Homotopy
    (equator.comp projection) where
  toFun := shrink
  continuous_toFun := shrink.continuous
  map_zero_left x := by
    obtain ⟨u,hu,he,_⟩ := x.property
    apply Subtype.ext
    have rep : (shrink (0,x)).val = projPt (shrinkVector 0 u) := by
      unfold shrink
      apply PlaneLocalClass.induced_rep <;> assumption
    apply rep.trans (Eq.trans ?_ he)
    apply congrArg projPt
    funext i
    induction i using Fin.lastCases <;>
      simp only [shrinkVector,Fin.snoc_castSucc,Fin.snoc_last,firstFive]
    simp
  map_one_left x := by
    obtain ⟨u,hu,he,_⟩ := x.property
    apply Subtype.ext
    have rep : (shrink (1,x)).val = projPt (shrinkVector 1 u) := by
      unfold shrink
      apply PlaneLocalClass.induced_rep <;> assumption
    apply rep.trans (Eq.trans ?_ (equator_rep (projection x) (firstFive u)
      (firstFive_ne u hu (he.symm ▸ x.property)) (projection_rep x u hu he).symm).symm)
    simp [shrinkVector]

theorem pushforward_factor (x : FourHomology cubic) :
    moveFourHomology equator (moveFourHomology projection x) =
      includeFourHomology cubic_subset_projective x := by
  rw [moveFourHomology_comp, ← moveFourHomology_inclusion]
  exact LinearMap.congr_fun (moveFourHomology_homotopy projectionHomotopy).symm x

theorem base_four_finrank : Module.finrank ℚ (FourHomology (points 4)) = 1 := by
  let _ := projectiveCW 4
  have sparse (n : ℕ) : ¬ (Nonempty (RelCWComplex.cell (points 4) n) ∧
      Nonempty (RelCWComplex.cell (points 4) (n+1))) := by
    rintro ⟨⟨i⟩,⟨j⟩⟩
    have hi := (show cellIndices 4 n from i).property
    have hj := (show cellIndices 4 (n+1) from j).property
    omega
  let ei : (cellIndices 4 4 →₀ ℤ) ≃+ ZHomology (points 4) 4 := by
    apply Classical.choice
    obtain ⟨_,_,e,_⟩ := Hatcher.ClassicalCW.homologyCellBasisOfSparseCells (points 4) sparse 4
    exact ⟨e.addCommGroupIsoToAddEquiv.trans (standardIntegralEquiv (points 4) 4).symm⟩
  let e : (cellIndices 4 4 →₀ ℚ) ≃ₗ[ℚ] FourHomology (points 4) :=
    (rationalBasisOfIntegral _ 4 ei).trans (supportedHomologyEquiv (points 4) 4).symm
  rw [← e.finrank_eq, Module.finrank_finsupp_self]
  decide

theorem equator_injective : Function.Injective (moveFourHomology equator) := by
  let p := moveFourHomology projection (yangYuClass 0)
  have hp : moveFourHomology equator p ≠ 0 := by
    rw [show p = _ from rfl, pushforward_factor]
    exact (yangYuPlane 0).ambient_class.trans_ne OMA.ProjectiveDegreeFour.standardClass_ne_zero
  have hp0 : p ≠ 0 := fun h => hp (by rw [h,map_zero])
  apply LinearMap.ker_eq_bot.mp
  apply le_antisymm _ bot_le
  intro x hx
  obtain ⟨q,hq⟩ := (finrank_eq_one_iff_of_nonzero' p hp0).mp base_four_finrank x
  change moveFourHomology equator x = 0 at hx
  rw [← hq,map_smul] at hx
  have hz := (smul_eq_zero.mp hx).resolve_right hp
  simp [← hq,hz]

theorem projection_kernel :
    LinearMap.ker (moveFourHomology projection) = LinearMap.ker geometricDegree := by
  rw [ker_geometricDegree]
  ext x
  change moveFourHomology projection x = 0 ↔ includeFourHomology cubic_subset_projective x = 0
  rw [← pushforward_factor]
  exact ⟨fun h => by rw [h,map_zero], fun h => equator_injective (h.trans (map_zero _).symm)⟩

end
end OMA.FermatFourfold.Pham.Infinity
