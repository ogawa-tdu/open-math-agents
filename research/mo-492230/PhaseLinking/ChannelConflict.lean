import PhaseLinking.ChannelDeletion
import PhaseLinking.EdgeStationarity

/-! A triangle whose closure product has nonzero imaginary part obstructs a
simultaneous optimum on all the vertex-deleted subgraphs. -/

namespace PhaseLinking

theorem delete_score_lt_of_nonreal {n m : ℕ} (hn : 1 ≤ n) (z : Observations (n+1) m)
    {a b c : Fin (n+1)} (hab : a < b) (hbc : b < c)
    (hi : (gram z a b * gram z b c * gram z c a).im ≠ 0) :
    ((n:ℝ)-1) * optimizedScore (fun _ => 1) z <
      ∑ h, optimizedScore (fun _ => 1) (deleteChannel h z) := by
  apply delete_score_lt hn z
  intro θ hθ
  by_contra! he
  apply hi
  apply triangle_im_zero_of_edge_sines z θ _ hab hbc
  apply edge_sine_zero_of_deletion_maxima
  · intro η
    exact (weightedScore_le_optimizedScore _ _ _).trans hθ.ge
  · intro h η
    have heq (t : Fin (n+1) → ℝ) :
        weightedScore (fun e => if e.1.1 ≠ h ∧ e.1.2 ≠ h then 1 else 0) z t =
        weightedScore (fun _ => 1) (deleteChannel h z) (deletePhases h t) := by
      rw [delete_weightedScore_eq]
      simp only [weightedScore, ite_mul, one_mul, zero_mul]
    rw [heq, heq]
    exact (weightedScore_le_optimizedScore _ _ _).trans (he h)

end PhaseLinking
