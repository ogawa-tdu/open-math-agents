import SparsePartition.ThreeLower
import SparsePartition.ThreeUpper

namespace SparsePartition

/-- With three active coordinates and d ≥ 6, a uniform partition into
three isolating groups exists precisely when at least four rows are available. -/
theorem three_group_measurements_iff {d m : ℕ} (hd : 6 ≤ d) :
    ThreeGroupsFeasible d m ↔ 4 ≤ m :=
  ⟨three_sparse_requires_four hd, fun hm => three_extra_rows hm (three_feasible_four hd)⟩

/-- The minimum is attained by one fixed four-row matrix and a decoder
that only uses its observation. -/
theorem least_three_group_measurements {d : ℕ} (hd : 6 ≤ d) :
    IsLeast {m : ℕ | ThreeGroupsFeasible d m} 4 :=
  ⟨three_feasible_four hd, fun _ hm => three_sparse_requires_four hd hm⟩

end SparsePartition
