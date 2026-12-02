import JointDiagonalization.Normalize
import JointDiagonalization.EntryBound
import JointDiagonalization.Intertwiner

/-! Attainment of the joint off-diagonal Frobenius loss in dimension two. -/

namespace JointDiagonalization

open scoped Matrix.Norms.Elementwise

private abbrev Triple := Mat 2 × Mat 2 × Mat 2

private noncomputable def tripleLoss (q : Triple) : ℝ :=
  Real.sqrt (offEnergy q.2.1) + Real.sqrt (offEnergy q.2.2)

private theorem continuous_tripleLoss : Continuous tripleLoss := by
  have hc : Continuous (offEnergy (n := 2)) := by
    unfold offEnergy
    apply continuous_finsetSum
    intro i _
    apply continuous_finsetSum
    intro j _
    by_cases hij : i = j
    · simpa only [hij, if_true] using (continuous_const : Continuous (fun _ : Mat 2 => (0 : ℝ)))
    · simp only [hij, if_false]
      fun_prop
  exact (Real.continuous_sqrt.comp (hc.comp (continuous_fst.comp continuous_snd))).add
    (Real.continuous_sqrt.comp (hc.comp (continuous_snd.comp continuous_snd)))

/-- Norm-one intertwiners and bounded image matrices form a compact set. -/
private def intertwiners (A B : Mat 2) (r s : ℝ) : Set Triple :=
  (Metric.sphere 0 1 ×ˢ (Metric.closedBall 0 r ×ˢ Metric.closedBall 0 s)) ∩
    {q | q.1 * A = q.2.1 * q.1 ∧ q.1 * B = q.2.2 * q.1}

private theorem compact_intertwiners (A B : Mat 2) (r s : ℝ) :
    IsCompact (intertwiners A B r s) := by
  apply ((isCompact_sphere (0 : Mat 2) 1).prod
    ((isCompact_closedBall (0 : Mat 2) r).prod (isCompact_closedBall (0 : Mat 2) s))).inter_right
  apply IsClosed.inter
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · exact isClosed_eq (by fun_prop) (by fun_prop)

/-- When the commutator is nonsingular, any norm-one intertwiner is invertible.
This lets us minimize on a compact set without losing a solution at a singular basis. -/
theorem hasMinimizer_of_nonsingular_commutator {A B : Mat 2}
    (hd : (A * B - B * A).det ≠ 0) : HasMinimizer A B := by
  let L := loss 1 A B
  obtain ⟨r, hr⟩ := exists_entry_bound A L
  obtain ⟨s, hs⟩ := exists_entry_bound B L
  let K := intertwiners A B (max 0 r) (max 0 s)
  have embed (V : BasisChange 2) (hV : loss V A B ≤ L) :
      ∃ P : Mat 2, (P, conjugate V A, conjugate V B) ∈ K := by
    obtain ⟨P, hn, hA, hB⟩ := exists_normalized_intertwiner V A B
    unfold loss at hV
    have ha : Real.sqrt (offEnergy (conjugate V A)) ≤ L := by
      linarith [Real.sqrt_nonneg (offEnergy (conjugate V B))]
    have hb : Real.sqrt (offEnergy (conjugate V B)) ≤ L := by
      linarith [Real.sqrt_nonneg (offEnergy (conjugate V A))]
    have hAr := (Matrix.norm_le_iff (le_max_left 0 r)).2
      (fun i j => (hr V ha i j).trans (le_max_right 0 r))
    have hBs := (Matrix.norm_le_iff (le_max_left 0 s)).2
      (fun i j => (hs V hb i j).trans (le_max_right 0 s))
    exact ⟨P, ⟨by simpa only [Set.mem_prod, Metric.mem_sphere, Metric.mem_closedBall,
      dist_zero_right] using And.intro hn (And.intro hAr hBs), hA, hB⟩⟩
  obtain ⟨P₀, h₀⟩ := embed 1 le_rfl
  obtain ⟨q, hq, hmin⟩ := (compact_intertwiners A B (max 0 r) (max 0 s)).exists_isMinOn
    ⟨_, h₀⟩ continuous_tripleLoss.continuousOn
  have hnorm : ‖q.1‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using hq.1.1
  have hn : q.1 ≠ 0 := by
    intro hz
    simp [hz] at hnorm
  have hU := isUnit_of_intertwines hd hn hq.2.1 hq.2.2
  have himage (M X : Mat 2) (hm : q.1 * M = X * q.1) : conjugate hU.unit M = X := by
    have hm' : (hU.unit : Mat 2) * M = X * (hU.unit : Mat 2) := by
      simpa only [hU.unit_spec] using hm
    unfold conjugate
    rw [hm', Units.mul_inv_cancel_right]
  have heq : loss hU.unit A B = tripleLoss q := by
    simp only [loss, tripleLoss, himage A _ hq.2.1, himage B _ hq.2.2]
  refine ⟨hU.unit, fun V => ?_⟩
  rw [heq]
  by_cases hV : loss V A B ≤ L
  · obtain ⟨P, hP⟩ := embed V hV
    exact (isMinOn_iff.mp hmin) (P, conjugate V A, conjugate V B) hP
  · have hle : tripleLoss q ≤ L :=
      (isMinOn_iff.mp hmin) (P₀, conjugate 1 A, conjugate 1 B) h₀
    exact hle.trans (le_of_not_ge hV)

end JointDiagonalization
