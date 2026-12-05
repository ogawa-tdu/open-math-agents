import SparsePartition.Matrix

namespace SparsePartition

/-- For each observation, the two Boolean fibers partition all coordinates.
    Each fiber must contain exactly one nonzero entry of every consistent signal. -/
def GroupsFeasible (d m : ℕ) : Prop :=
  ∃ (A : Matrix (Fin m) (Fin d) ℝ) (c : (Fin m → ℝ) → Fin d → Bool),
    ∀ x : Fin d → ℝ, (supportFin x).card = 2 →
      ∀ b : Bool, ∃! i, x i ≠ 0 ∧ c (A.mulVec x) i = b

private theorem two_colors_cover (p q b : Bool) (hpq : p ≠ q) : p = b ∨ q = b := by
  cases p <;> cases q <;> cases b <;> simp_all

theorem groupsFeasible_iff_matrixFeasible (d m : ℕ) :
    GroupsFeasible d m ↔ MatrixFeasible d m := by
  classical
  constructor
  · rintro ⟨A, c, hc⟩
    refine ⟨A, c, ?_⟩
    intro x hcard i hi j hj hij hcolor
    obtain ⟨p, _, unique⟩ := hc x hcard (c (A.mulVec x) i)
    have hi' : x i ≠ 0 := by simpa [supportFin] using hi
    have hj' : x j ≠ 0 := by simpa [supportFin] using hj
    exact hij ((unique i ⟨hi', rfl⟩).trans (unique j ⟨hj', hcolor.symm⟩).symm)
  · rintro ⟨A, c, hc⟩
    refine ⟨A, c, ?_⟩
    intro x hcard b
    obtain ⟨p, q, hpq, hs⟩ := Finset.card_eq_two.mp hcard
    have hp : p ∈ supportFin x := by simp [hs]
    have hq : q ∈ supportFin x := by simp [hs]
    have hdiff := hc x hcard p hp q hq hpq
    have ex : ∃ i, x i ≠ 0 ∧ c (A.mulVec x) i = b := by
      rcases two_colors_cover _ _ b hdiff with h | h
      · exact ⟨p, by simpa [supportFin] using hp, h⟩
      · exact ⟨q, by simpa [supportFin] using hq, h⟩
    obtain ⟨i, hi, ci⟩ := ex
    refine ⟨i, ⟨hi, ci⟩, ?_⟩
    rintro j ⟨hj, cj⟩
    by_contra hne
    exact hc x hcard j (by simpa [supportFin] using hj)
      i (by simpa [supportFin] using hi) hne (cj.trans ci.symm)

end SparsePartition
