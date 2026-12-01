import HodgeFermatChamberGluing

/-! # All-outer chamber barycentres in the affine Pham joins -/

namespace OMA.FermatFourfold.AffineSkeleton.PuncturedJoin
noncomputable section
variable {m : ℕ}

def outerLabels (b : Fin (m + 1) → Fin 2) : Labels (m + 1) := fun i => if b i = 0 then 0 else 2

def baryWeights : Weights (m + 1) :=
  ⟨fun _ => 1/(m+1 : ℝ), fun _ => by positivity, by
    simp [show (m : ℝ) + 1 ≠ 0 by positivity]⟩

def outerBarycentre (b : Fin (m + 1) → Fin 2) : skeleton (m + 1) := glue (outerLabels b, baryWeights)

def punctures : Set (skeleton (m + 1)) := Set.range outerBarycentre

@[simp] theorem weights_outerBarycentre (b : Fin (m + 1) → Fin 2) :
    weights (outerBarycentre b) = baryWeights := weights_glue _

@[simp] theorem outerLabels_ne_one (b : Fin (m + 1) → Fin 2) (i : Fin (m + 1)) : outerLabels b i ≠ 1 := by
  unfold outerLabels
  split <;> decide

theorem glue_mem_punctures (a : Labels (m + 1)) (t : Weights (m + 1)) :
    glue (a,t) ∈ punctures ↔ (∀ i, a i ≠ 1) ∧ t = baryWeights := by
  constructor
  · rintro ⟨b, h⟩
    obtain ⟨ht, ha⟩ := (glue_eq_iff _ _ _ _).mp h.symm
    subst t
    exact ⟨fun i => ha i (by change 1 / ((m : ℝ) + 1) ≠ 0; positivity) ▸ outerLabels_ne_one b i, rfl⟩
  · rintro ⟨ha, rfl⟩
    let b : Fin (m + 1) → Fin 2 := fun i => if a i = 0 then 0 else 1
    refine ⟨b, (glue_eq_iff ..).mpr ⟨rfl, fun i _ => ?_⟩⟩
    have h := ha i
    generalize e : a i = k at h
    fin_cases k <;> simp_all [b, outerLabels]

theorem outerBarycentre_injective : Function.Injective (outerBarycentre (m := m)) := by
  intro a b he
  have h := ((glue_eq_iff ..).mp he).2
  funext i
  have eqn := h i (by change 1 / ((m : ℝ) + 1) ≠ 0; positivity)
  unfold outerLabels at eqn
  generalize e : a i = j at eqn ⊢
  generalize f : b i = k at eqn ⊢
  fin_cases j <;> fin_cases k <;> simp_all

end
end OMA.FermatFourfold.AffineSkeleton.PuncturedJoin
