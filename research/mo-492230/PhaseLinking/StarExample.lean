import PhaseLinking.StarBound

/-! The expected star bound on the unit-weight triangle. -/

namespace PhaseLinking

open MeasureTheory

theorem unit_triangle_weights :
    (∑ _ : Edge 3, (1 : ℝ)) = 3 ∧ maxWeightedDegree (fun _ : Edge 3 => 1) = 2 := by
  let e01 : Edge 3 := ⟨(0, 1), by decide⟩
  let e02 : Edge 3 := ⟨(0, 2), by decide⟩
  let e12 : Edge 3 := ⟨(1, 2), by decide⟩
  have hall : (Finset.univ : Finset (Edge 3)) = {e01, e02, e12} := by decide
  have hd (h : Fin 3) : weightedDegree (fun _ : Edge 3 => 1) h = 2 := by
    fin_cases h <;> norm_num [weightedDegree, hall, e01, e02, e12] <;> norm_cast
  constructor
  · norm_num [hall, e01, e02, e12]
    norm_cast
  · simp [maxWeightedDegree, funext hd]

/-- On a unit-weight triangle the hub fixes two edges; the third contributes
the expected cosine of the closure phase. -/
theorem unit_triangle_star_bound (m : ℕ) :
    2 + triangleMean m ≤ ∫ z, optimizedScore (fun _ => 1) z ∂noiseLaw 3 m := by
  have h := expected_optimizedScore_ge_max_star (n := 3) (m := m) (fun _ => 1)
    (fun _ => zero_le_one) (le_refl (triangleMean m))
  rw [unit_triangle_weights.1, unit_triangle_weights.2] at h
  linarith

/-- Exact specialization of the general lower bound to three equal edges and two looks. -/
theorem unit_triangle_two_sample_bound :
    2 + Real.pi / 6 ≤ ∫ z, optimizedScore (fun _ => 1) z ∂noiseLaw 3 2 := by
  have h := two_sample_star_bound (n := 3) (fun _ => 1) (fun _ => zero_le_one)
  rw [unit_triangle_weights.1, unit_triangle_weights.2] at h
  linarith

end PhaseLinking
