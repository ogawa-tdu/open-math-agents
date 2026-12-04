import HodgeFermatFlagFibresJoinPoints

/-! # Disjoint Euclidean neighborhoods at the punctures of a Fermat join -/

namespace OMA.FermatFourfold.AffineSkeleton.PuncturedJoin

noncomputable section
variable {m : ℕ}

abbrev PositiveWeights (m : ℕ) := {t : Weights (m + 1) // ∀ i, 0 < t.val i}

def openChamber (a : Labels (m + 1)) : Set (skeleton (m + 1)) :=
  Set.range (fun t : (PositiveWeights m) => glue (a,t.val))

theorem glue_mem_openChamber (a b : Labels (m + 1)) (t : Weights (m + 1)) :
    glue (b,t) ∈ openChamber a ↔ b = a ∧ ∀ i, 0 < t.val i := by
  constructor
  · rintro ⟨u,hu⟩
    obtain ⟨ht,ha⟩ := (glue_eq_iff ..).mp hu.symm
    refine ⟨funext (fun i => ha i (ht ▸ (u.property i).ne')), ht ▸ u.property⟩
  · rintro ⟨rfl,h⟩
    exact ⟨⟨t,h⟩,rfl⟩

theorem openChamber_open (a : Labels (m + 1)) : IsOpen (openChamber a) := by
  apply (glue_isQuotientMap (m + 1)).isOpen_preimage.mp
  have eq : glue ⁻¹' openChamber a = ({a} : Set (Labels (m + 1))) ×ˢ
      {t : Weights (m + 1) | ∀ i, 0 < t.val i} := by
    ext ⟨b,t⟩
    exact glue_mem_openChamber a b t
  rw [eq]
  apply (isOpen_discrete _).prod
  rw [show {t : Weights (m + 1) | ∀ i, 0 < t.val i} = ⋂ i, {t : Weights (m + 1) | 0 < t.val i} by ext; simp]
  exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const ((continuous_apply i).comp continuous_subtype_val)

theorem openChamber_disjoint {a b : Labels (m + 1)} (h : a ≠ b) : Disjoint (openChamber a) (openChamber b) := by
  apply Set.disjoint_left.mpr
  rintro x ⟨t,rfl⟩ hx
  exact h ((glue_mem_openChamber _ _ _).mp hx).1

def positiveWeightsEquiv (a : Labels (m + 1)) : openChamber a ≃ₜ (PositiveWeights m) where
  toFun x := ⟨weights x.val, by
    obtain ⟨t,ht⟩ := x.property
    rw [← ht, weights_glue]; exact t.property⟩
  invFun t := ⟨glue (a,t.val), t, rfl⟩
  left_inv x := by
    apply Subtype.ext
    obtain ⟨t,ht⟩ := x.property
    change glue (a,weights x.val) = x.val
    rw [← ht, weights_glue]
  right_inv t := Subtype.ext (weights_glue _)
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    change Continuous (fun x : openChamber a => (x.val.val.val i ^ 3).re)
    exact Complex.continuous_re.comp (((continuous_apply i).comp
      (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val))).pow 3)
  continuous_invFun := ((glue_continuous (m + 1)).comp (continuous_const.prodMk continuous_subtype_val)).subtype_mk _

def chamberCoordinates (m : ℕ) : Set (Fin m → ℝ) := {u | (∀ i, 0 < u i) ∧ ∑ i, u i < 1}

theorem chamberCoordinates_open : IsOpen (chamberCoordinates m) := by
  change IsOpen ({u : Fin m → ℝ | ∀ i, 0 < u i} ∩ {u | ∑ i, u i < 1})
  rw [show {u : Fin m → ℝ | ∀ i, 0 < u i} = ⋂ i, {u | 0 < u i} by ext; simp]
  exact (isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)).inter
    (isOpen_lt (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)

private def toPositive (u : (chamberCoordinates m)) : (PositiveWeights m) := by
  let v : Fin (m + 1) → ℝ := Fin.cons (1 - ∑ i, u.val i) u.val
  have hv (i : Fin (m + 1)) : 0 < v i := by
    cases i using Fin.cases with
    | zero => exact sub_pos.mpr u.property.2
    | succ i => exact u.property.1 i
  exact ⟨⟨v, fun i => (hv i).le, by simp [v, Fin.sum_univ_succ]⟩,hv⟩

def chamberCoordinateEquiv : (PositiveWeights m) ≃ₜ (chamberCoordinates m) where
  toFun t := ⟨fun i => t.val.val i.succ, fun i => t.property _, by
    have h := t.val.property.2
    rw [Fin.sum_univ_succ] at h
    linarith [t.property 0]⟩
  invFun := toPositive
  left_inv t := by
    apply Subtype.ext
    apply Subtype.ext
    funext i
    cases i using Fin.cases with
    | zero =>
      change 1 - ∑ i : Fin m, t.val.val i.succ = t.val.val 0
      have h := t.val.property.2
      rw [Fin.sum_univ_succ] at h
      linarith
    | succ i => rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_pi fun i => (continuous_apply i.succ).comp
    (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    cases i using Fin.cases with
    | zero => exact continuous_const.sub (continuous_finsetSum _ fun i _ => (continuous_apply i).comp continuous_subtype_val)
    | succ i => exact (continuous_apply i).comp continuous_subtype_val

theorem outerBarycentre_mem_openChamber (b : Fin (m + 1) → Fin 2) :
    outerBarycentre b ∈ openChamber (outerLabels b) :=
  (glue_mem_openChamber ..).mpr ⟨rfl, fun _ => by change 0 < 1 / ((m : ℝ) + 1); positivity⟩

end
end OMA.FermatFourfold.AffineSkeleton.PuncturedJoin
