import SparsePartition.GeneralLowerProjection
import SparsePartition.Groups
import SparsePartition.Lower
import SparsePartition.Upper

namespace SparsePartition

private theorem transport_two_colors {d m : ℕ} {α β : Type*} (e : α ≃ β)
    (A : Matrix (Fin m) (Fin d) ℝ) (c : (Fin m → ℝ) → Fin d → α)
    (hc : ∀ x : Fin d → ℝ, (supportFin x).card = 2 →
      ∀ b : α, ∃! i, x i ≠ 0 ∧ c (A.mulVec x) i = b) :
    ∀ x : Fin d → ℝ, (supportFin x).card = 2 →
      ∀ b : β, ∃! i, x i ≠ 0 ∧ e (c (A.mulVec x) i) = b := by
  intro x hx b
  simpa only [e.eq_symm_apply] using hc x hx (e.symm b)

/-- The finite-color definition specializes to the original Boolean pair decoder. -/
theorem sparse_two_iff_feasible {d m : ℕ} : SparseGroupsFeasible 2 d m ↔ Feasible d m := by
  classical
  apply Iff.trans _ ((groupsFeasible_iff_matrixFeasible d m).trans (matrixFeasible_iff d m))
  let e : Fin 2 ≃ Bool := Fintype.equivOfCardEq (by decide)
  constructor
  · rintro ⟨A, c, hc⟩
    exact ⟨A, fun y i => e (c y i), transport_two_colors e A c hc⟩
  · rintro ⟨A, c, hc⟩
    exact ⟨A, fun y i => e.symm (c y i), transport_two_colors e.symm A c hc⟩

/-- A newly added coordinate can be measured directly. If it is active,
the other active coordinate lies among the old coordinates. -/
private theorem add_measured_coordinate {d m : ℕ} (h : Feasible d m) :
    Feasible (d + 1) (m + 1) := by
  obtain ⟨A, color, hc⟩ := h
  let B : Fin (d + 1) → Fin (m + 1) → ℝ :=
    Fin.cases (Fin.cases 1 (fun _ => 0)) (fun i => Fin.cases 0 (A i))
  let c (y : Fin (m + 1) → ℝ) : Fin (d + 1) → Bool :=
    if y 0 = 0 then Fin.cases false (color (fun t => y t.succ))
    else Fin.cases true (fun _ => false)
  refine ⟨B, c, ?_⟩
  intro i j a b hij ha hb
  cases i using Fin.cases <;> cases j using Fin.cases
  case zero.zero => exact (hij rfl).elim
  case zero.succ j => simp [c, obs, B, ha]
  case succ.zero i => simp [c, obs, B, hb]
  case succ.succ i j =>
    simp [c, obs, B]
    exact hc i j a b (fun he => hij (congrArg Fin.succ he)) ha hb

/-- For two active entries in dimension greater than two, the exact
measurement count is the smaller of three and the cost of observing all but two. -/
theorem two_sparse_general_iff {d m : ℕ} (hd : 2 < d) :
    SparseGroupsFeasible 2 d m ↔ min (d - 2) 3 ≤ m := by
  constructor
  · intro scheme
    have base := sparse_two_iff_feasible.mp scheme
    by_contra hn
    by_cases hlarge : 5 ≤ d
    · exact not_feasible_five_two (extra_rows (by omega : m ≤ 2) (restrict_coordinates hlarge base))
    have cases : d = 3 ∨ d = 4 := by omega
    rcases cases with rfl | rfl
    · exact not_feasible_five_two (extra_rows (by omega : m + 1 + 1 ≤ 2)
        (add_measured_coordinate (add_measured_coordinate base)))
    · exact not_feasible_five_two (extra_rows (by omega : m + 1 ≤ 2) (add_measured_coordinate base))
  · intro hm
    by_cases hshort : d - 2 ≤ 3
    · exact sparse_extra_rows (by omega : d - 2 ≤ m)
        (sparse_feasible_all_but_two (by decide) (by omega))
    · exact sparse_two_iff_feasible.mpr (extra_rows (by omega : 3 ≤ m) (feasible_three d))

end SparsePartition
