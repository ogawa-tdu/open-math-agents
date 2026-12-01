import HodgeFermatFlagFibresJoinPoints

/-! # Continuous ray coordinates and the central deformation of the punctured join -/

namespace OMA.FermatFourfold.AffineSkeleton.PuncturedJoin
namespace CentralDeformation
open scoped unitInterval
noncomputable section
variable {m : ℕ}

def representative (x : skeleton (m + 1)) := (glue_surjective (m + 1) x).choose

theorem representative_glue (x : skeleton (m + 1)) : glue (representative x) = x :=
  (glue_surjective (m + 1) x).choose_spec

def rayMass (x : skeleton (m + 1)) (i : Fin (m + 1)) (k : Fin 3) : ℝ :=
  if (representative x).1 i = k then (weights x).val i else 0

theorem rayMass_glue (a : Labels (m + 1)) (t : Weights (m + 1)) (i : Fin (m + 1)) (k : Fin 3) :
    rayMass (glue (a,t)) i k = if a i = k then t.val i else 0 := by
  rw [rayMass, weights_glue]
  by_cases hzero : t.val i = 0
  · simp [hzero]
  · let p := representative (glue (a,t))
    have h := (glue_eq_iff p.1 a p.2 t).mp (representative_glue _)
    have hl := h.2 i (h.1.symm ▸ hzero)
    change (if p.1 i = k then t.val i else 0) = _
    rw [hl]

theorem continuous_rayMass (i : Fin (m + 1)) (k : Fin 3) :
    Continuous (fun x : skeleton (m + 1) => rayMass x i k) := by
  rw [(glue_isQuotientMap (m + 1)).continuous_iff]
  have hl : Continuous (fun a : Labels (m + 1) => if a i = k then (1 : ℝ) else 0) := continuous_of_discreteTopology
  have ht : Continuous (fun t : Weights (m + 1) => t.val i) := (continuous_apply i).comp continuous_subtype_val
  apply (hl.comp continuous_fst |>.mul (ht.comp continuous_snd)).congr
  rintro ⟨a,t⟩
  simp only [Function.comp_apply, rayMass_glue]
  split <;> simp_all

theorem continuous_weight (i : Fin (m + 1)) : Continuous (fun x : skeleton (m + 1) => (weights x).val i) := by
  change Continuous (fun x : skeleton (m + 1) => (x.val.val i ^ 3).re)
  exact Complex.continuous_re.comp (((continuous_apply i).comp
    (continuous_subtype_val.comp continuous_subtype_val)).pow 3)

/-- Outer rays shrink to the vertex and grow out along the distinguished ray.
The factor `1-s` makes the endpoint the same central barycentre for every start. -/
def movedMass (s : I) (x : skeleton (m + 1)) (i : Fin (m + 1)) (k : Fin 3) : ℝ :=
  if k = 1 then max ((1-s.val) * (2 * rayMass x i 1 - (weights x).val i) + s.val) 0
  else max ((1-s.val) * rayMass x i k - s.val) 0

theorem movedMass_nonneg (s : I) (x : skeleton (m + 1)) (i : Fin (m + 1)) (k : Fin 3) :
    0 ≤ movedMass s x i k := by unfold movedMass; split <;> exact le_max_right _ _

theorem continuous_movedMass (i : Fin (m + 1)) (k : Fin 3) :
    Continuous (fun p : I × skeleton (m + 1) => movedMass p.1 p.2 i k) := by
  have hs : Continuous (fun p : I × skeleton (m + 1) => p.1.val) := continuous_subtype_val.comp continuous_fst
  have hr (j : Fin 3) := (continuous_rayMass i j).comp (continuous_snd : Continuous (Prod.snd : I × skeleton (m + 1) → _))
  have hw := (continuous_weight i).comp (continuous_snd : Continuous (Prod.snd : I × skeleton (m + 1) → _))
  by_cases h : k = 1
  · simp only [movedMass,h,if_true]
    exact (((continuous_const.sub hs).mul ((continuous_const.mul (hr 1)).sub hw)).add hs).max continuous_const
  · simp only [movedMass,h,if_false]
    exact (((continuous_const.sub hs).mul (hr k)).sub hs).max continuous_const

def nextLabel (s : I) (a : Fin 3) (t : ℝ) : Fin 3 :=
  if a = 1 ∨ (1-s.val)*t ≤ s.val then 1 else a

def nextWeight (s : I) (a : Fin 3) (t : ℝ) : ℝ :=
  if a = 1 then (1-s.val)*t+s.val else |(1-s.val)*t-s.val|

theorem nextWeight_nonneg (s : I) (a : Fin 3) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ nextWeight s a t := by
  unfold nextWeight
  split
  · exact add_nonneg (mul_nonneg (sub_nonneg.mpr s.property.2) ht) s.property.1
  · exact abs_nonneg _

theorem movedMass_labelled (s : I) (a : Labels (m + 1)) (t : Weights (m + 1)) (i : Fin (m + 1)) (k : Fin 3) :
    movedMass s (glue (a,t)) i k =
      if nextLabel s (a i) (t.val i) = k then nextWeight s (a i) (t.val i) else 0 := by
  have hs := s.property.1
  have ht := mul_nonneg (sub_nonneg.mpr s.property.2) (t.property.1 i)
  simp only [movedMass, rayMass_glue, weights_glue, nextLabel, nextWeight]
  by_cases ha : a i = 1 <;> by_cases hk : k = 1 <;> by_cases he : a i = k <;>
    by_cases h : (1-s.val)*t.val i ≤ s.val <;>
    simp_all [max_def, abs_of_nonpos] <;> (try split_ifs) <;>
    (repeat' intro) <;> first | solve_by_elim [Ne.symm] | linarith |
      rw [abs_of_pos (by linarith)]

def total (s : I) (x : skeleton (m + 1)) : ℝ := ∑ i, ∑ k, movedMass s x i k

theorem total_labelled (s : I) (a : Labels (m + 1)) (t : Weights (m + 1)) :
    total s (glue (a,t)) = ∑ i, nextWeight s (a i) (t.val i) := by
  simp [total, movedMass_labelled]

theorem continuous_total : Continuous (fun p : I × skeleton (m + 1) => total p.1 p.2) :=
  continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun k _ => continuous_movedMass i k

end
end CentralDeformation
end OMA.FermatFourfold.AffineSkeleton.PuncturedJoin
