import HodgeFermatFlagFibresJoinWeights

/-! # The central deformation avoids every removed barycentre -/

namespace OMA.FermatFourfold.AffineSkeleton.PuncturedJoin.CentralDeformation
open scoped unitInterval
noncomputable section
variable {m : ℕ}

/-- A uniform tuple of outer output weights, including the zero tuple, can
arise only from a puncture. -/
private theorem forbidden_preimage (s : I) (a : Labels (m + 1)) (t : Weights (m + 1)) (w : ℝ)
    (hw : ∀ i, nextWeight s (a i) (t.val i) = w)
    (hl : ∀ i, w ≠ 0 → nextLabel s (a i) (t.val i) ≠ 1) :
    glue (a,t) ∈ punctures := by
  have hs := s.property.1
  have hf := sub_nonneg.mpr s.property.2
  have hw0 : 0 ≤ w := (hw 0) ▸ nextWeight_nonneg s (a 0) (t.property.1 0)
  have fixed (i : Fin (m + 1)) : (1-s.val)*t.val i = w+s.val := by
    have wi := hw i
    have ht := mul_nonneg hf (t.property.1 i)
    by_cases hc : a i = 1
    · have hz : w = 0 := by
        by_contra hn
        exact hl i hn (by simp [nextLabel, hc])
      simp only [nextWeight, hc, if_true] at wi
      linarith
    · simp only [nextWeight, hc, if_false] at wi
      by_cases h : (1-s.val)*t.val i ≤ s.val
      · have hz : w = 0 := by
          by_contra hn
          exact hl i hn (by simp [nextLabel, h])
        rw [hz, abs_eq_zero] at wi
        linarith
      · rw [abs_of_pos (sub_pos.mpr (lt_of_not_ge h))] at wi
        linarith
  have hf' : 1-s.val ≠ 0 := by
    intro h
    have h0 := fixed 0
    rw [h, zero_mul] at h0
    linarith
  have ht (i : Fin (m + 1)) : t.val i = t.val 0 :=
    mul_left_cancel₀ hf' ((fixed i).trans (fixed 0).symm)
  have hwcard : ((m : ℝ)+1) * t.val 0 = 1 := by
    have hsum := t.property.2
    simpa only [Finset.sum_congr rfl (fun i _ => ht i), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] using hsum
  have heq : t = baryWeights := Subtype.ext (funext fun i => by
    change t.val i = 1/((m:ℝ)+1)
    rw [ht i, eq_div_iff (by positivity)]
    linarith)
  apply (glue_mem_punctures ..).mpr
  refine ⟨fun i hc => ?_, heq⟩
  have hti : t.val i = 1/((m:ℝ)+1) := congrArg (fun u : Weights (m + 1) => u.val i) heq
  have hn : w ≠ 0 := by
    have wi := hw i
    rw [nextWeight, if_pos hc, hti] at wi
    have hpos := mul_pos (lt_of_le_of_ne hf (Ne.symm hf')) (by positivity : (0:ℝ) < 1/((m:ℝ)+1))
    linarith
  exact hl i hn (by simp [nextLabel, hc])

theorem total_pos (s : I) (x : skeleton (m + 1)) (hx : x ∉ punctures) : 0 < total s x := by
  obtain ⟨⟨a,t⟩, rfl⟩ := glue_surjective (m + 1) x
  rw [total_labelled]
  have h (i : Fin (m + 1)) := nextWeight_nonneg s (a i) (t.property.1 i)
  by_contra! hn
  have he : ∑ i, nextWeight s (a i) (t.val i) = 0 :=
    le_antisymm hn (Finset.sum_nonneg fun i _ => h i)
  exact hx (forbidden_preimage s a t 0
    (fun i => (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => h j)).mp he i (Finset.mem_univ i))
    (by simp))

def normalizeWeights (s : I) (a : Labels (m + 1)) (t : Weights (m + 1)) (hx : glue (a,t) ∉ punctures) :
    Weights (m + 1) := ⟨fun i => nextWeight s (a i) (t.val i) / total s (glue (a,t)),
      fun i => div_nonneg (nextWeight_nonneg s (a i) (t.property.1 i)) (total_pos s _ hx).le,
      by rw [← Finset.sum_div, ← total_labelled, div_self (total_pos s _ hx).ne']⟩

def output (s : I) (a : Labels (m + 1)) (t : Weights (m + 1)) (hx : glue (a,t) ∉ punctures) : skeleton (m + 1) :=
  glue (fun i => nextLabel s (a i) (t.val i), normalizeWeights s a t hx)

theorem output_avoids (s : I) (a : Labels (m + 1)) (t : Weights (m + 1)) (hx : glue (a,t) ∉ punctures) :
    output s a t hx ∉ punctures := by
  intro hp
  obtain ⟨hlabels, hweights⟩ := (glue_mem_punctures ..).mp hp
  apply hx
  apply forbidden_preimage s a t (1 / ((m:ℝ)+1) * total s (glue (a,t)))
  · intro i
    have hi := congrArg (fun q : Weights (m + 1) => q.val i) hweights
    exact (div_eq_iff (total_pos s _ hx).ne').mp hi
  · exact fun i _ => hlabels i

end
end OMA.FermatFourfold.AffineSkeleton.PuncturedJoin.CentralDeformation
