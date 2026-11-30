import PhaseLinking.CycleBound

/-! Phase linking on an oriented cycle with unit edge weights. -/

namespace PhaseLinking

noncomputable section

/-- Edge `i` is oriented from vertex `i` to its cyclic successor. -/
def cycleScore {n : ℕ} (φ θ : Fin n → ℝ) : ℝ :=
  ∑ i, Real.cos (φ i - (θ i - θ (finRotate n i)))

/-- Principal value of the sum of the observed edge phases, in `(-π,π]`. -/
def closurePhase {n : ℕ} (φ : Fin n → ℝ) : ℝ :=
  ((∑ i, φ i : ℝ) : Real.Angle).toReal

/-- Restricting every vertex phase to the original box `[-π,π]` leaves the score range unchanged. -/
theorem cycleScore_image_box {n : ℕ} (φ : Fin n → ℝ) :
    cycleScore φ '' {θ | ∀ i, θ i ∈ Set.Icc (-Real.pi) Real.pi} = Set.range (cycleScore φ) := by
  ext s
  constructor
  · rintro ⟨θ, _, rfl⟩
    exact ⟨θ, rfl⟩
  · rintro ⟨θ, rfl⟩
    refine ⟨fun i => (θ i : Real.Angle).toReal, fun i => ?_, ?_⟩
    · exact ⟨(Real.Angle.neg_pi_lt_toReal _).le, Real.Angle.toReal_le_pi _⟩
    · apply Finset.sum_congr rfl
      intro i _
      have harg : ((φ i - ((θ i : Real.Angle).toReal -
          (θ (finRotate n i) : Real.Angle).toReal) : ℝ) : Real.Angle) =
          ((φ i - (θ i - θ (finRotate n i)) : ℝ) : Real.Angle) := by simp
      simpa only [Real.Angle.cos_coe] using congrArg Real.Angle.cos harg

private theorem coe_sum_angle {n : ℕ} (φ : Fin n → ℝ) :
    ((∑ i, φ i : ℝ) : Real.Angle) = ∑ i, (φ i : Real.Angle) :=
  map_sum Real.Angle.coeHom φ Finset.univ

private theorem abs_principal_le (x : ℝ) : |(x : Real.Angle).toReal| ≤ |x| := by
  by_cases hleft : -Real.pi < x
  · by_cases hright : x ≤ Real.pi
    · rw [Real.Angle.toReal_coe_eq_self_iff.mpr ⟨hleft, hright⟩]
    · exact (Real.Angle.abs_toReal_le_pi _).trans ((le_of_not_ge hright).trans (le_abs_self _))
  · exact (Real.Angle.abs_toReal_le_pi _).trans (by linarith [neg_le_abs x])

/-- The magnitudes of the principal edge residuals dominate the magnitude of the closure phase. -/
private theorem closure_le_sum_residual {n : ℕ} (φ θ : Fin n → ℝ) :
    |closurePhase φ| ≤ ∑ i, |((φ i - (θ i - θ (finRotate n i)) : ℝ) : Real.Angle).toReal| := by
  let r : Fin n → ℝ := fun i => φ i - (θ i - θ (finRotate n i))
  let p : Fin n → ℝ := fun i => (r i : Real.Angle).toReal
  have hs : ∑ i, r i = ∑ i, φ i := by
    simp only [r, Finset.sum_sub_distrib, Equiv.sum_comp, sub_self, sub_zero]
  have hp : ((∑ i, p i : ℝ) : Real.Angle) = ((∑ i, φ i : ℝ) : Real.Angle) := by
    rw [← hs, coe_sum_angle p, coe_sum_angle r]
    simp [p]
  change |((∑ i, φ i : ℝ) : Real.Angle).toReal| ≤ ∑ i, |p i|
  rw [← hp]
  exact (abs_principal_le _).trans (Finset.abs_sum_le_sum_abs _ _)

/-- A zero-sum list of increments on a cycle admits vertex potentials. -/
private theorem exists_potential {G : Type*} [AddCommGroup G] {n : ℕ}
    (f : Fin n → G) (hs : ∑ i, f i = 0) :
    ∃ g : Fin n → G, ∀ i, g (finRotate n i) = g i + f i := by
  cases n with
  | zero => exact ⟨Fin.elim0, fun i => i.elim0⟩
  | succ m =>
    let F (k : ℕ) : G := if h : k < m + 1 then f ⟨k, h⟩ else 0
    let prefixSum (k : ℕ) := ∑ j ∈ Finset.range k, F j
    have hF (i : Fin (m+1)) : F i.val = f i := dif_pos i.isLt
    have hstep (k : ℕ) : prefixSum (k+1) = prefixSum k + F k := Finset.sum_range_succ F k
    have hlast : prefixSum (m+1) = 0 := by
      rw [← hs]
      change (∑ j ∈ Finset.range (m+1), F j) = ∑ i, f i
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl (fun i _ => hF i)
    refine ⟨fun i => prefixSum i.val, fun i => ?_⟩
    change prefixSum (finRotate (m+1) i).val = prefixSum i.val + f i
    by_cases hi : i = Fin.last m
    · subst i
      rw [finRotate_last]
      change prefixSum 0 = prefixSum m + f (Fin.last m)
      have hm : F m = f (Fin.last m) := hF (Fin.last m)
      rw [← hm, ← hstep, hlast]
      simp [prefixSum]
    · rw [coe_finRotate_of_ne_last hi]
      exact (Finset.sum_range_succ F i.val).trans (by rw [hF i])

/-- All edge residuals can be made equal modulo a full turn. -/
theorem exists_equal_residuals {n : ℕ} (hn : 0 < n) (φ : Fin n → ℝ) :
    ∃ θ : Fin n → ℝ, ∀ i,
      ((φ i - (θ i - θ (finRotate n i)) : ℝ) : Real.Angle) =
        ((closurePhase φ / n : ℝ) : Real.Angle) := by
  let a : ℝ := closurePhase φ / n
  have hna : (n : ℝ) * a = closurePhase φ := by
    dsimp [a]
    field_simp
  let f : Fin n → Real.Angle := fun i => (a : Real.Angle) - (φ i : Real.Angle)
  have hsum : ∑ i, f i = 0 := by
    simp only [f, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [← Real.Angle.natCast_mul_eq_nsmul, hna, closurePhase, Real.Angle.coe_toReal,
      coe_sum_angle, sub_self]
  obtain ⟨g, hg⟩ := exists_potential f hsum
  refine ⟨fun i => (g i).toReal, fun i => ?_⟩
  change _ = (a : Real.Angle)
  simp only [Real.Angle.coe_sub, Real.Angle.coe_toReal, hg i, f]
  abel

/-- Exact optimum for arbitrary observed edge phases on a unit-weight cycle. -/
theorem cycleScore_isGreatest {n : ℕ} (hn : 2 ≤ n) (φ : Fin n → ℝ) :
    IsGreatest (Set.range (cycleScore φ)) (n * Real.cos (closurePhase φ / n)) := by
  constructor
  · obtain ⟨θ, hθ⟩ := exists_equal_residuals (by omega : 0 < n) φ
    refine ⟨θ, ?_⟩
    unfold cycleScore
    have heq (i : Fin n) : Real.cos (φ i - (θ i - θ (finRotate n i))) =
        Real.cos (closurePhase φ / n) := by
      simpa only [Real.Angle.cos_coe] using congrArg Real.Angle.cos (hθ i)
    simpa using
      (Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => heq i))
  · rintro _ ⟨θ, rfl⟩
    let r := fun i => ((φ i - (θ i - θ (finRotate n i)) : ℝ) : Real.Angle)
    have h := sum_cos_le_cycle_bound hn (fun i => |(r i).toReal|)
      (fun i => ⟨abs_nonneg _, Real.Angle.abs_toReal_le_pi _⟩)
      ⟨abs_nonneg (closurePhase φ), Real.Angle.abs_toReal_le_pi _⟩ (closure_le_sum_residual φ θ)
    have ha : |closurePhase φ| / n = |closurePhase φ / n| := by simp [abs_div]
    simpa only [cycleScore, r, Real.cos_abs, Real.Angle.cos_toReal, Real.Angle.cos_coe, ha] using h

end

end PhaseLinking
