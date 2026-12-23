import HodgeFermatFlagFibresJoinRegular
import Mathlib.Topology.Homotopy.Contractible

/-! # Contracting the complement of the all-outer Pham chamber barycentres -/

namespace OMA.FermatFourfold.AffineSkeleton.PuncturedJoin
namespace CentralDeformation
open scoped unitInterval
noncomputable section
variable {m : ℕ}

abbrev Complement (m : ℕ) := ↥(puncturesᶜ : Set (skeleton (m + 1)))

private theorem rep_avoids (x : (Complement m)) : glue (representative x.val) ∉ punctures := by
  rw [representative_glue]
  exact x.property

def trajectory (s : I) (x : (Complement m)) : (Complement m) :=
  ⟨output s (representative x.val).1 (representative x.val).2 (rep_avoids x),
    output_avoids s _ _ (rep_avoids x)⟩

private def branchPoint (k : Fin 3) (t : ℝ) : ℂ :=
  cubicRoot ^ k.val * (t ^ ((3 : ℝ)⁻¹) : ℝ)

private theorem coordinate_output (s : I) (a : Labels (m + 1)) (t : Weights (m + 1))
    (hx : glue (a,t) ∉ punctures) (i : Fin (m + 1)) :
    (output s a t hx).val.val i =
      ∑ k, branchPoint k (movedMass s (glue (a,t)) i k / total s (glue (a,t))) := by
  rw [Finset.sum_eq_single (nextLabel s (a i) (t.val i))]
  · rw [movedMass_labelled, if_pos rfl]
    rfl
  · intro k _ hk
    rw [movedMass_labelled, if_neg hk.symm]
    simp [branchPoint]
  · simp

private theorem trajectory_coordinate (s : I) (x : (Complement m)) (i : Fin (m + 1)) :
    (trajectory s x).val.val.val i = ∑ k, branchPoint k (movedMass s x.val i k / total s x.val) := by
  change (output s (representative x.val).1 (representative x.val).2 (rep_avoids x)).val.val i = _
  simpa only [Prod.mk.eta, representative_glue] using
    coordinate_output s (representative x.val).1 (representative x.val).2 (rep_avoids x) i

set_option maxHeartbeats 1200000 in
theorem continuous_trajectory : Continuous (fun p : I × (Complement m) => trajectory p.1 p.2) := by
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  change Continuous (fun p : I × (Complement m) => (trajectory p.1 p.2).val.val.val i)
  have hp : Continuous (fun p : I × (Complement m) => (p.1, p.2.val)) :=
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have hk (k : Fin 3) : Continuous (fun p : I × (Complement m) =>
      branchPoint k (movedMass p.1 p.2.val i k / total p.1 p.2.val)) := by
    have h1 : Continuous (fun p : I × (Complement m) => movedMass p.1 p.2.val i k) :=
      Continuous.comp (f := fun p : I × (Complement m) => (p.1, p.2.val))
        (g := fun q : I × skeleton (m + 1) => movedMass q.1 q.2 i k) (continuous_movedMass i k) hp
    have h2 : Continuous (fun p : I × (Complement m) => total p.1 p.2.val) :=
      Continuous.comp (f := fun p : I × (Complement m) => (p.1, p.2.val))
        (g := fun q : I × skeleton (m + 1) => total q.1 q.2) continuous_total hp
    have h3 := Continuous.div (f := fun p : I × (Complement m) => movedMass p.1 p.2.val i k)
      (g := fun p : I × (Complement m) => total p.1 p.2.val) h1 h2
      (fun p => (total_pos p.1 p.2.val p.2.property).ne')
    exact continuous_const.mul (Complex.continuous_ofReal.comp
      ((Real.continuous_rpow_const (by norm_num : 0 ≤ (3 : ℝ)⁻¹)).comp h3))
  exact (continuous_finsetSum _ fun k _ => hk k).congr (fun p => (trajectory_coordinate p.1 p.2 i).symm)

private theorem output_zero (a : Labels (m + 1)) (t : Weights (m + 1)) (hx : glue (a,t) ∉ punctures) :
    output 0 a t hx = glue (a,t) := by
  have hw (i : Fin (m + 1)) : nextWeight 0 (a i) (t.val i) = t.val i := by
    simp [nextWeight, abs_of_nonneg (t.property.1 i)]
  have hm : total 0 (glue (a,t)) = 1 := by simpa only [total_labelled, hw] using t.property.2
  have he : normalizeWeights 0 a t hx = t := by
    apply Subtype.ext
    funext i
    simp [normalizeWeights, hw, hm]
  apply (glue_eq_iff ..).mpr
  refine ⟨he, fun i hn => ?_⟩
  have ht : 0 < t.val i := lt_of_le_of_ne (t.property.1 i) (he ▸ hn).symm
  by_cases h : a i = 1 <;> simp [nextLabel, h, ht.not_ge]

def central : (Complement m) :=
  ⟨glue (fun _ => (1 : Fin 3),baryWeights), fun hp => ((glue_mem_punctures ..).mp hp).1 0 rfl⟩

private theorem output_one (a : Labels (m + 1)) (t : Weights (m + 1)) (hx : glue (a,t) ∉ punctures) :
    output 1 a t hx = central.val := by
  have hw (i : Fin (m + 1)) : nextWeight 1 (a i) (t.val i) = 1 := by simp [nextWeight]
  have hm : total 1 (glue (a,t)) = (m:ℝ)+1 := by simp [total_labelled, hw]
  apply (glue_eq_iff ..).mpr
  constructor
  · apply Subtype.ext
    funext i
    simp [normalizeWeights, baryWeights, hw, hm]
  · intro i _
    simp [nextLabel]

def contraction (m : ℕ) : ContinuousMap.Homotopy (ContinuousMap.id (Complement m)) (ContinuousMap.const _ central) where
  toFun := fun p => trajectory p.1 p.2
  continuous_toFun := continuous_trajectory
  map_zero_left := fun x => Subtype.ext ((output_zero _ _ (rep_avoids x)).trans (representative_glue _))
  map_one_left := fun x => Subtype.ext (output_one _ _ (rep_avoids x))

end
end CentralDeformation

/-- Removing all the all-outer full-chamber barycentres leaves a contractible space. -/
theorem punctureComplement_contractible (m : ℕ) : ContractibleSpace (puncturesᶜ : Set (skeleton (m + 1))) :=
  (contractible_iff_id_nullhomotopic _).mpr ⟨CentralDeformation.central, ⟨CentralDeformation.contraction m⟩⟩

end OMA.FermatFourfold.AffineSkeleton.PuncturedJoin
