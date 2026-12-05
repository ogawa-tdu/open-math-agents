import Mathlib

namespace SparsePartition

/-- A linear measurement restricted to a signal with entries a and b at i and j. -/
def obs {d m : ℕ} (A : Fin d → Fin m → ℝ) (i j : Fin d) (a b : ℝ) : Fin m → ℝ :=
  fun t => a * A i t + b * A j t

/-- A fixed sensing matrix and an observation-dependent two-coloring work
uniformly over both support locations and both nonzero real amplitudes. -/
def Feasible (d m : ℕ) : Prop :=
  ∃ A : Fin d → Fin m → ℝ, ∃ color : (Fin m → ℝ) → Fin d → Bool,
    ∀ (i j : Fin d) (a b : ℝ), i ≠ j → a ≠ 0 → b ≠ 0 →
      color (obs A i j a b) i ≠ color (obs A i j a b) j

theorem restrict_coordinates {d D m : ℕ} (hd : d ≤ D) (h : Feasible D m) :
    Feasible d m := by
  obtain ⟨A, c, hc⟩ := h
  let e (i : Fin d) : Fin D := ⟨i.val, Nat.lt_of_lt_of_le i.isLt hd⟩
  refine ⟨fun i => A (e i), fun y i => c y (e i), ?_⟩
  intro i j a b hij ha hb
  apply hc (e i) (e j) a b _ ha hb
  exact fun eq => hij (Fin.ext (congrArg (fun k : Fin D => k.val) eq))

theorem extra_rows {d m M : ℕ} (hm : m ≤ M) (h : Feasible d m) : Feasible d M := by
  obtain ⟨A, c, hc⟩ := h
  let B (i : Fin d) (t : Fin M) : ℝ := if ht : t.val < m then A i ⟨t.val, ht⟩ else 0
  let takeRows (y : Fin M → ℝ) (t : Fin m) := y ⟨t.val, Nat.lt_of_lt_of_le t.isLt hm⟩
  refine ⟨B, fun y => c (takeRows y), ?_⟩
  intro i j a b hij ha hb
  have eq : takeRows (obs B i j a b) = obs A i j a b := by
    funext t
    simp [takeRows, obs, B, t.isLt]
  change c (takeRows (obs B i j a b)) i ≠ c (takeRows (obs B i j a b)) j
  rw [eq]
  exact hc i j a b hij ha hb

end SparsePartition
