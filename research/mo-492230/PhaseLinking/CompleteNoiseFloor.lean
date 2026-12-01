import PhaseLinking.ChannelComparison
import PhaseLinking.StarBound
import PhaseLinking.ThresholdSequence

/-! Lower bounds which distinguish bounded sample size from bounded channel count. -/

namespace PhaseLinking

open MeasureTheory Filter
open scoped Topology
noncomputable section

theorem twice_edgeCount {n : ℕ} (hn : 1 ≤ n) :
    (n.choose 2 : ℝ)*2 = (n:ℝ)*((n:ℝ)-1) := by
  have h := Nat.choose_succ_right_eq n 1
  rw [Nat.choose_one_right] at h
  exact_mod_cast h

private theorem degree_zero_complete (k : ℕ) :
    weightedDegree (fun _ : Edge (k+1) => 1) 0 = (k : ℝ) := by
  classical
  let inc : Fin k → Edge (k+1) := fun i => ⟨(0, i.succ), Fin.succ_pos i⟩
  unfold weightedDegree
  rw [← Finset.sum_filter]
  calc
    _ = ∑ _ : Fin k, (1:ℝ) := by
      symm
      apply Finset.sum_bij (fun i _ => inc i)
      · intro i _
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩
      · intro i _ j _ h
        exact Fin.succ_injective _ (congrArg (fun e : Edge (k+1) => e.1.2) h)
      · intro e he
        have hp := (Finset.mem_filter.mp he).2
        have h₀ : e.1.1 = 0 := hp.resolve_right (ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) e.2))
        have h₁ : e.1.2 ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) e.2)
        obtain ⟨j,hj⟩ := Fin.exists_succ_eq_of_ne_zero h₁
        exact ⟨j, Finset.mem_univ _, Subtype.ext (Prod.ext h₀.symm hj)⟩
      · intros; rfl
    _ = _ := by simp

theorem starCoefficient_pos {m : ℕ} (hm : 1 ≤ m) : 0 < starCoefficient m := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  exact mul_pos (by positivity) (overlapMean_pos k)

private theorem starCoefficient_le_one {m : ℕ} (hm : 1 ≤ m) : starCoefficient m ≤ 1 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have h := overlapMean_sq_le k
  have hk : 1 / ((k:ℝ)+1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hu : overlapMean k ≤ 1 := by nlinarith [h.trans hk]
  exact (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ Real.pi/4)).trans
    (by linarith [Real.pi_lt_four])

theorem starCoefficient_antitone_pos : Antitone (fun k => starCoefficient (k+1)) := by
  apply antitone_nat_of_succ_le
  intro k
  rw [starCoefficient_succ (Nat.succ_pos k)]
  exact mul_le_of_le_one_left (starCoefficient_pos (Nat.succ_pos k)).le
    ((div_le_one (by positivity)).mpr (by linarith))

/-- Pinning one channel gives both a dimension floor and a sample-size floor. -/
theorem complete_noise_floors {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) :
    2/(n:ℝ) ≤ meanEdgeScore n m ∧ starCoefficient m ≤ meanEdgeScore n m := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  let b := starCoefficient (l+1)
  have hb : b ≤ triangleMean (l+1) := triangleMean_ge_overlap l
  have hs := expected_optimizedScore_ge_star (n := k+1) (fun _ => 1) (fun _ => zero_le_one) 0 hb
  rw [degree_zero_complete] at hs
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, card_channel_edges] at hs
  have hcount := twice_edgeCount (n := k+1) (by omega)
  simp only [Nat.cast_add_one, add_sub_cancel_right] at hcount
  have hkn : 1 ≤ k := by omega
  have hk : (1:ℝ) ≤ k := by exact_mod_cast hkn
  have hnum : (k:ℝ) ≤ ((k+1).choose 2 : ℝ) := by nlinarith [mul_nonneg (sub_nonneg.mpr hk) (Nat.cast_nonneg (α := ℝ) k)]
  have hden : (0:ℝ) < (k+1).choose 2 := by exact_mod_cast Nat.choose_pos hn
  have hbpos : 0 ≤ b := (starCoefficient_pos hm).le
  have hb1 : b ≤ 1 := starCoefficient_le_one hm
  change 2 / ((k+1:ℕ):ℝ) ≤ _ / _ ∧ b ≤ _ / _
  constructor
  · rw [le_div_iff₀ hden, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    change (2:ℝ) * _ ≤ (∫ z, optimizedScore (fun _ => 1) z ∂noiseLaw (k+1) (l+1)) * _
    push_cast
    have he := mul_le_mul_of_nonneg_right (le_trans (by nlinarith [mul_nonneg hbpos (sub_nonneg.mpr hnum)] : (k:ℝ) ≤ _) hs) (show 0 ≤ (k:ℝ)+1 by positivity)
    linarith [he]
  · rw [le_div_iff₀ hden]
    exact le_trans (by nlinarith [mul_nonneg (sub_nonneg.mpr hb1) (Nat.cast_nonneg (α := ℝ) k)]) hs

end
end PhaseLinking
