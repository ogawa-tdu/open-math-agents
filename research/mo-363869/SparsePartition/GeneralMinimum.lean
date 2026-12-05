import SparsePartition.GeneralLowerProjection
import SparsePartition.GeneralUpperList
import SparsePartition.FourBasic

namespace SparsePartition

/-- The minimum number of noiseless real linear observations allowing a
partition for every exactly k-sparse signal. Its attainment below assumes k > 0. -/
noncomputable def partitionNumber (k d : ℕ) : ℕ := sInf {m | SparseGroupsFeasible k d m}

private theorem feasible_identity {k d : ℕ} (hk : 0 < k) : SparseGroupsFeasible k d d := by
  apply sparse_feasible_of_pair_list hk (1 : Matrix (Fin d) (Fin d) ℝ)
  intro x _ hy distinct
  have eq : x 1 = x 0 := by simpa only [Matrix.one_mulVec] using hy 1
  exact (by decide : (1 : Fin 3) ≠ 0) (distinct (congrArg supportFin eq))

theorem partitionNumber_isLeast {k d : ℕ} (hk : 0 < k) :
    IsLeast {m | SparseGroupsFeasible k d m} (partitionNumber k d) := by
  refine ⟨Nat.sInf_mem ⟨d, feasible_identity hk⟩, ?_⟩
  intro m hm
  exact Nat.sInf_le hm

/-- For fixed length and sparsity, feasible row counts form an upper interval. -/
theorem feasible_iff_partitionNumber_le {k d m : ℕ} (hk : 0 < k) :
    SparseGroupsFeasible k d m ↔ partitionNumber k d ≤ m :=
  ⟨fun h => (partitionNumber_isLeast hk).2 h,
    fun h => sparse_extra_rows h (partitionNumber_isLeast hk).1⟩

/-- A uniform partition is possible at the ceiling of 3k/2. -/
theorem sparse_feasible_ceil_three_halves {k d : ℕ} (hk : 0 < k) :
    SparseGroupsFeasible k d ((3 * k + 1) / 2) := by
  by_cases hd : (3 * k + 1) / 2 ≤ d
  · obtain ⟨A, hA⟩ := exists_sparse_pair_list hk (by omega : 3*k ≤ 2*((3*k+1)/2)) hd
    exact sparse_feasible_of_pair_list hk A hA
  · exact sparse_extra_rows (by omega : d ≤ (3*k+1)/2) (feasible_identity hk)

/-- The upper and lower bounds differ by at most one for 3 ≤ k < d.
The d−2 term also covers short signals. -/
theorem partitionNumber_bounds {k d : ℕ} (hk : 3 ≤ k) (hkd : k < d) :
    min (d - 2) (3*k/2) ≤ partitionNumber k d ∧
    partitionNumber k d ≤ min (d - 2) ((3*k+1)/2) := by
  have pos : 0 < k := by omega
  have least := partitionNumber_isLeast (d := d) pos
  exact ⟨sparse_requires_min_three_halves hk hkd least.1,
    le_min (least.2 (sparse_feasible_all_but_two pos (by omega)))
      (least.2 (sparse_feasible_ceil_three_halves pos))⟩

/-- For every even sparsity k = 2q ≥ 4 the bounds coincide. -/
theorem partitionNumber_even {q d : ℕ} (hq : 2 ≤ q) (hd : 2*q < d) :
    partitionNumber (2*q) d = min (d-2) (3*q) := by
  obtain ⟨lo, hi⟩ := partitionNumber_bounds (k := 2*q) (by omega) hd
  have floor_eq : 3*(2*q)/2 = 3*q := by omega
  have ceil_eq : (3*(2*q)+1)/2 = 3*q := by omega
  exact le_antisymm (by simpa only [ceil_eq] using hi) (by simpa only [floor_eq] using lo)

/-- Once the signal is long enough, the minimum for 2q active coordinates is 3q. -/
theorem partitionNumber_even_long {q d : ℕ} (hq : 2 ≤ q) (hd : 3*q + 2 ≤ d) :
    partitionNumber (2*q) d = 3*q := by
  rw [partitionNumber_even hq (by omega), min_eq_right (by omega : 3*q ≤ d-2)]

/-- The six-observation result is the q=2 instance of the even-sparsity formula. -/
theorem four_group_measurements_iff {d m : ℕ} (hd : 8 ≤ d) :
    FourGroupsFeasible d m ↔ 6 ≤ m := by
  have hp : partitionNumber 4 d = 6 := partitionNumber_even_long (q := 2) (by decide) hd
  exact (feasible_iff_partitionNumber_le (k := 4) (d := d) (m := m) (by decide)).trans (by rw [hp])

theorem four_feasible_six {d : ℕ} (hd : 8 ≤ d) : FourGroupsFeasible d 6 :=
  (four_group_measurements_iff hd).2 le_rfl

theorem least_four_group_measurements {d : ℕ} (hd : 8 ≤ d) :
    IsLeast {m | FourGroupsFeasible d m} 6 :=
  ⟨(four_group_measurements_iff hd).2 le_rfl, fun _ hm => (four_group_measurements_iff hd).1 hm⟩

end SparsePartition
