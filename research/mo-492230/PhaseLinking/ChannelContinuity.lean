import PhaseLinking.Star

/-! Compact angular optimization and its dependence on the observed Gram phases. -/

namespace PhaseLinking

open Set
noncomputable section

private instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
private instance : CompactSpace Real.Angle :=
  inferInstanceAs (CompactSpace (AddCircle (2 * Real.pi)))

attribute [local fun_prop] Real.Angle.continuous_cos

private def angularScore {n : ℕ} (w : Edge n → ℝ) (φ : Edge n → Real.Angle)
    (θ : Fin n → Real.Angle) : ℝ :=
  ∑ e, w e * Real.Angle.cos (φ e - (θ e.1.1 - θ e.1.2))

private theorem continuous_angularScore {n : ℕ} (w : Edge n → ℝ) :
    Continuous (Function.uncurry (angularScore w)) := by
  unfold Function.uncurry angularScore
  fun_prop

private def gramAngles {n m : ℕ} (z : Observations n m) (e : Edge n) : Real.Angle :=
  (gram z e.1.1 e.1.2).arg

private theorem weightedScore_angles {n m : ℕ} (w : Edge n → ℝ) (z : Observations n m)
    (θ : Fin n → ℝ) :
    weightedScore w z θ = angularScore w (gramAngles z) (fun i => (θ i : Real.Angle)) := by
  simp only [weightedScore, angularScore, gramAngles, ← Real.Angle.coe_sub, Real.Angle.cos_coe]

private theorem score_range {n m : ℕ} (w : Edge n → ℝ) (z : Observations n m) :
    range (weightedScore w z) = angularScore w (gramAngles z) '' univ := by
  ext t
  constructor
  · rintro ⟨θ, rfl⟩
    exact ⟨_, mem_univ _, (weightedScore_angles w z θ).symm⟩
  · rintro ⟨θ, _, rfl⟩
    refine ⟨fun i => (θ i).toReal, ?_⟩
    rw [weightedScore_angles]
    simp only [Real.Angle.coe_toReal]

/-- The optimal score is attained by a real vector of channel phases. -/
theorem exists_weightedScore_eq_optimizedScore {n m : ℕ} (w : Edge n → ℝ)
    (z : Observations n m) : ∃ θ, weightedScore w z θ = optimizedScore w z := by
  have hc : Continuous (angularScore w (gramAngles z)) :=
    (continuous_angularScore w).comp (Continuous.prodMk_right (gramAngles z))
  have hK := isCompact_univ.image hc
  have hne := (Set.univ_nonempty : (univ : Set (Fin n → Real.Angle)).Nonempty).image
    (angularScore w (gramAngles z))
  have H := hK.sSup_mem hne
  rwa [← score_range] at H

theorem weightedScore_le_optimizedScore {n m : ℕ} (w : Edge n → ℝ) (z : Observations n m)
    (θ : Fin n → ℝ) : weightedScore w z θ ≤ optimizedScore w z := by
  apply le_csSup _ (mem_range_self θ)
  rw [score_range]
  exact (isCompact_univ.image ((continuous_angularScore w).comp
    (Continuous.prodMk_right (gramAngles z)))).bddAbove

@[fun_prop] theorem continuous_observation {n m : ℕ} (i : Fin n) (k : Fin m) :
    Continuous (fun z : Observations n m => observation z i k) := by
  exact Complex.equivRealProdCLM.symm.continuous.comp (show Continuous (fun z : Observations n m =>
    (z (i,k,0), z (i,k,1))) by fun_prop)

@[fun_prop] theorem continuous_gram {n m : ℕ} (i j : Fin n) :
    Continuous (fun z : Observations n m => gram z i j) := by
  unfold gram
  fun_prop

/-- Off-diagonal Gram entries may cross a branch cut. Their circular phases nevertheless
depend continuously on the observations wherever the entries are nonzero. -/
theorem continuousAt_optimizedScore {n m : ℕ} (w : Edge n → ℝ) (z : Observations n m)
    (hz : ∀ e : Edge n, gram z e.1.1 e.1.2 ≠ 0) : ContinuousAt (optimizedScore w) z := by
  have hφ : ContinuousAt (gramAngles (n := n) (m := m)) z := by
    apply continuousAt_pi.mpr
    intro e
    have h := (continuous_gram (n := n) (m := m) e.1.1 e.1.2).continuousAt (x := z)
    exact (Complex.continuousAt_arg_coe_angle (hz e)).comp (f := fun s : Observations n m =>
      gram s e.1.1 e.1.2) h
  have hsup := isCompact_univ.continuous_sSup (f := angularScore w) (continuous_angularScore w)
  have he : optimizedScore (m := m) w = fun s => sSup (angularScore w (gramAngles s) '' univ) :=
    funext fun s => congrArg sSup (score_range w s)
  rw [he]
  exact hsup.continuousAt.comp (f := gramAngles (n := n) (m := m)) hφ

end
end PhaseLinking
