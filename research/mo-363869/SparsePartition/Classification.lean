import SparsePartition.GeneralOddMinimum
import SparsePartition.GeneralBoundaryFive
import SparsePartition.GeneralTwo
import SparsePartition.ThreeMinimum

namespace SparsePartition

/-- Closed form for the number of rows needed to isolate a positive number of
active coordinates. Natural-number division in (3*k+1)/2 gives the ceiling. -/
def partitionThreshold (k d : ℕ) : ℕ :=
  if k = 1 ∨ d ≤ k then 0
  else if k = 2 then min (d-2) 3
  else if k = 3 then min (d-2) 4
  else if k = 5 ∧ d = 10 then 7
  else min (d-2) ((3*k+1)/2)

private theorem partitionNumber_one (d : ℕ) : partitionNumber 1 d = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply (feasible_iff_partitionNumber_le (by decide : 0 < 1)).mp
  refine ⟨0, fun _ _ => 0, ?_⟩
  intro x hx b
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hx
  have hn : x i ≠ 0 := by
    have : i ∈ supportFin x := by simp [hi]
    simpa [supportFin] using this
  refine ⟨i, ⟨hn, Subsingleton.elim _ _⟩, ?_⟩
  rintro j ⟨hj, _⟩
  have hm : j ∈ supportFin x := by simpa [supportFin] using hj
  simpa [hi] using hm

private theorem partitionNumber_of_length_le {k d : ℕ} (hk : 0 < k) (hd : d ≤ k) :
    partitionNumber k d = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply (feasible_iff_partitionNumber_le hk).mp
  apply sparse_feasible_iff_fiber_colorable.mpr
  let e : Fin d ↪ Fin k :=
    ⟨Fin.castLE hd, fun _ _ h => Fin.ext (congrArg (fun j : Fin k => j.val) h)⟩
  refine ⟨0, fun y => ⟨SimpleGraph.Coloring.mk e ?_⟩⟩
  exact fun {_ _} h => e.injective.ne h.1

private theorem partitionNumber_three {d : ℕ} (hd : 3 < d) :
    partitionNumber 3 d = min (d-2) 4 := by
  have least := partitionNumber_isLeast (d := d) (by decide : 0 < 3)
  have lo := sparse_requires_min_three_halves (by decide : 3 ≤ 3) hd least.1
  apply le_antisymm _ lo
  apply le_min (least.2 (sparse_feasible_all_but_two (by decide) (by omega)))
  by_cases long : 6 ≤ d
  · exact least.2 (three_feasible_four long)
  · exact (least.2 (sparse_feasible_all_but_two (by decide) (by omega))).trans (by omega)

/-- Minimum measurement count for every positive sparsity and every finite
signal length. The only exceptional pair in the k ≥ 4, d > k branch is (5,10). -/
theorem partitionNumber_classification {k d : ℕ} (hk : 0 < k) :
    partitionNumber k d = partitionThreshold k d := by
  by_cases h1 : k = 1
  · subst k
    simpa only [partitionThreshold, true_or, if_true] using partitionNumber_one d
  by_cases hlen : d ≤ k
  · simpa [partitionThreshold, hlen] using partitionNumber_of_length_le hk hlen
  have hkd : k < d := by omega
  by_cases h2 : k = 2
  · subst k
    have exact_two : partitionNumber 2 d = min (d-2) 3 := by
      apply le_antisymm
      · exact (partitionNumber_isLeast (by decide : 0 < 2)).2 ((two_sparse_general_iff hkd).2 le_rfl)
      · exact (two_sparse_general_iff hkd).1 (partitionNumber_isLeast (by decide : 0 < 2)).1
    simpa [partitionThreshold, hlen] using exact_two
  by_cases h3 : k = 3
  · subst k
    simpa [partitionThreshold, hlen] using partitionNumber_three hkd
  by_cases ex : k = 5 ∧ d = 10
  · obtain ⟨rfl,rfl⟩ := ex
    have least := partitionNumber_isLeast (d := 10) (by decide : 0 < 5)
    have hi := least.2 five_sparse_ten_feasible_seven
    have lo : 7 ≤ partitionNumber 5 10 :=
      sparse_requires_min_three_halves (by decide : 3 ≤ 5) (by decide : 5 < 10) least.1
    exact le_antisymm hi lo
  simp only [partitionThreshold, h1, hlen, or_self, h2, h3, ex, if_false]
  let p := k / 2
  have hp : 2 ≤ p := by dsimp [p]; omega
  have split : k = 2*p ∨ k = 2*p+1 := by dsimp [p]; omega
  rcases split with he | ho
  · have h := partitionNumber_even (d := d) hp (by omega)
    rw [he]
    simpa only [show (3*(2*p)+1)/2 = 3*p by omega] using h
  · have h := partitionNumber_odd (d := d) hp (by omega) (by omega)
    rw [ho]
    simpa only [show (3*(2*p+1)+1)/2 = 3*p+2 by omega] using h

/-- For every positive sparsity, this numerical test is necessary and
sufficient for the existence of a single matrix and an observation-only decoder. -/
theorem sparse_feasible_classification {k d m : ℕ} (hk : 0 < k) :
    SparseGroupsFeasible k d m ↔ partitionThreshold k d ≤ m := by
  rw [← partitionNumber_classification (d := d) hk]
  exact feasible_iff_partitionNumber_le hk

end SparsePartition
