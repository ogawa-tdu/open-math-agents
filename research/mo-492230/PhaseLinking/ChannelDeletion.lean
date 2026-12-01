import PhaseLinking.ChannelContinuity

/-! Deleting one channel counts every edge with the same multiplicity. -/

namespace PhaseLinking

noncomputable section

theorem card_channel_edges (n : ℕ) : Fintype.card (Edge n) = n.choose 2 := by
  rw [Fintype.card_subtype]
  simpa using (Finset.card_product_filter_lt (s := (Finset.univ : Finset (Fin n))))

/-- Restrict the observations to the channels other than `h`, retaining their order. -/
def deleteChannel {n m : ℕ} (h : Fin (n+1)) (z : Observations (n+1) m) : Observations n m :=
  fun p => z (h.succAbove p.1, p.2)

def deletePhases {n : ℕ} (h : Fin (n+1)) (θ : Fin (n+1) → ℝ) : Fin n → ℝ :=
  fun i => θ (h.succAbove i)

private def retainedEdge {n : ℕ} (h : Fin (n+1)) (e : Edge n) : Edge (n+1) :=
  ⟨(h.succAbove e.1.1, h.succAbove e.1.2), Fin.strictMono_succAbove h e.2⟩

theorem delete_weightedScore_eq {n m : ℕ} (h : Fin (n+1)) (z : Observations (n+1) m)
    (θ : Fin (n+1) → ℝ) :
    weightedScore (fun _ => 1) (deleteChannel h z) (deletePhases h θ) =
      ∑ e : Edge (n+1), if e.1.1 ≠ h ∧ e.1.2 ≠ h then
        Real.cos ((gram z e.1.1 e.1.2).arg - (θ e.1.1 - θ e.1.2)) else 0 := by
  classical
  rw [← Finset.sum_filter]
  unfold weightedScore
  simp only [one_mul]
  apply Finset.sum_bij (fun e _ => retainedEdge h e)
  · intro e he
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.succAbove_ne _, h.succAbove_ne _⟩
  · intro a ha b hb hab
    apply Subtype.ext
    apply Prod.ext
    · exact Fin.succAbove_right_injective (congrArg (fun e : Edge (n+1) => e.1.1) hab)
    · exact Fin.succAbove_right_injective (congrArg (fun e : Edge (n+1) => e.1.2) hab)
  · intro e he
    obtain ⟨hi, hj⟩ := (Finset.mem_filter.mp he).2
    obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hi
    obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hj
    have hij : i < j := (Fin.strictMono_succAbove h).lt_iff_lt.mp (by simpa only [hi,hj] using e.2)
    exact ⟨⟨(i,j), hij⟩, Finset.mem_univ _, Subtype.ext (Prod.ext hi hj)⟩
  · intro e he
    rfl

/-- Summing the unoptimized scores after all possible deletions counts an edge
once for each channel other than its two endpoints. -/
theorem sum_delete_weightedScore {n m : ℕ} (hn : 1 ≤ n) (z : Observations (n+1) m)
    (θ : Fin (n+1) → ℝ) :
    (∑ h, weightedScore (fun _ => 1) (deleteChannel h z) (deletePhases h θ)) =
      ((n:ℝ)-1) * weightedScore (fun _ => 1) z θ := by
  classical
  simp_rw [delete_weightedScore_eq]
  rw [Finset.sum_comm]
  unfold weightedScore
  simp only [one_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have hs : Finset.univ.filter (fun h => e.1.1 ≠ h ∧ e.1.2 ≠ h) =
      ({e.1.1,e.1.2} : Finset (Fin (n+1)))ᶜ := by
    ext h
    simp [ne_comm]
  rw [hs, Finset.card_compl, Fintype.card_fin]
  have hp : ({e.1.1,e.1.2} : Finset (Fin (n+1))).card = 2 := by simp [e.2.ne]
  rw [hp, show n+1-2 = n-1 by omega, Nat.cast_sub hn, Nat.cast_one]

theorem delete_score_le {n m : ℕ} (hn : 1 ≤ n) (z : Observations (n+1) m) :
    ((n:ℝ)-1) * optimizedScore (fun _ => 1) z ≤
      ∑ h, optimizedScore (fun _ => 1) (deleteChannel h z) := by
  obtain ⟨θ, hθ⟩ := exists_weightedScore_eq_optimizedScore (fun _ => 1) z
  rw [← hθ, ← sum_delete_weightedScore hn]
  exact Finset.sum_le_sum fun h _ => weightedScore_le_optimizedScore _ _ _

/-- A strict improvement in at least one restricted problem for every global optimizer
makes the bound from averaging over deletions strict. -/
theorem delete_score_lt {n m : ℕ} (hn : 1 ≤ n) (z : Observations (n+1) m)
    (hfail : ∀ θ, weightedScore (fun _ => 1) z θ = optimizedScore (fun _ => 1) z →
      ∃ h, weightedScore (fun _ => 1) (deleteChannel h z) (deletePhases h θ) <
        optimizedScore (fun _ => 1) (deleteChannel h z)) :
    ((n:ℝ)-1) * optimizedScore (fun _ => 1) z <
      ∑ h, optimizedScore (fun _ => 1) (deleteChannel h z) := by
  obtain ⟨θ, hθ⟩ := exists_weightedScore_eq_optimizedScore (fun _ => 1) z
  obtain ⟨h, hh⟩ := hfail θ hθ
  rw [← hθ, ← sum_delete_weightedScore hn]
  exact Finset.sum_lt_sum (fun i _ => weightedScore_le_optimizedScore _ _ _)
    ⟨h, Finset.mem_univ _, hh⟩

end
end PhaseLinking
