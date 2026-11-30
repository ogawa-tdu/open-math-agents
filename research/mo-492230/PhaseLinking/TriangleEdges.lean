import PhaseLinking.Triangle

/-! Identifying the oriented triangle score with the original sum over unordered pairs. -/

namespace PhaseLinking

open scoped ComplexConjugate
noncomputable section

theorem gram_reverse {n m : ℕ} (z : Observations n m) (i j : Fin n) :
    gram z j i = conj (gram z i j) := by
  simp [gram, map_sum, mul_comm]

private theorem reverse_score (a : ℂ) (t s : ℝ) :
    Real.cos (a.arg - (t - s)) = Real.cos ((conj a).arg - (s - t)) := by
  have he : (((conj a).arg - (s - t) : ℝ) : Real.Angle) = -((a.arg - (t - s) : ℝ) : Real.Angle) := by
    simp only [Real.Angle.coe_sub, Complex.arg_conj_coe_angle]
    abel
  simpa only [Real.Angle.cos_neg, Real.Angle.cos_coe] using (congrArg Real.Angle.cos he).symm

/-- For three channels with unit weights, orienting the last edge from 2 to 0 gives
the same score as the original complete-graph objective, for every dataset. -/
theorem optimizedScore_triangle_eq {m : ℕ} (z : Observations 3 m) :
    optimizedScore (fun _ => 1) z = sSup (Set.range (cycleScore
      (trianglePhases (gram z 0 1) (gram z 1 2) (gram z 2 0)))) := by
  unfold optimizedScore
  congr 2
  funext θ
  let e01 : Edge 3 := ⟨(0, 1), by decide⟩
  let e02 : Edge 3 := ⟨(0, 2), by decide⟩
  let e12 : Edge 3 := ⟨(1, 2), by decide⟩
  have hall : (Finset.univ : Finset (Edge 3)) = {e01, e02, e12} := by decide
  have hrev := reverse_score (gram z 0 2) (θ 0) (θ 2)
  rw [← gram_reverse] at hrev
  simp [weightedScore, hall, e01, e02, e12, cycleScore, Fin.sum_univ_three, trianglePhases]
  linarith only [hrev]

end
end PhaseLinking
