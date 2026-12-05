import SparsePartition.ThreeBasic
import SparsePartition.ThreeKernel
import SparsePartition.ThreeFiber

namespace SparsePartition

theorem three_restrict_coordinates {d D m : ℕ} (hd : d ≤ D)
    (h : ThreeGroupsFeasible D m) : ThreeGroupsFeasible d m :=
  sparse_restrict_coordinates hd h

theorem three_extra_rows {d m M : ℕ} (hm : m ≤ M)
    (h : ThreeGroupsFeasible d m) : ThreeGroupsFeasible d M :=
  sparse_extra_rows hm h

/-- No choice of three real measurements can partition every exactly
three-sparse signal of length at least six into three isolating groups. -/
theorem three_measurements_impossible {d : ℕ} (hd : 6 ≤ d) :
    ¬ ThreeGroupsFeasible d 3 := by
  intro scheme
  obtain ⟨A, c, hc⟩ := three_restrict_coordinates hd scheme
  obtain ⟨h, hz, hs3, hs4⟩ := kernel_three_or_four A
  exact three_fiber_obstruction A c h hz hs3 hs4 hc

/-- At least four rows are necessary, including when zero, one or two
measurements are allowed as possible competing schemes. -/
theorem three_sparse_requires_four {d m : ℕ} (hd : 6 ≤ d) (scheme : ThreeGroupsFeasible d m) :
    4 ≤ m := by
  by_contra hm
  exact three_measurements_impossible hd (three_extra_rows (by omega : m ≤ 3) scheme)

end SparsePartition
