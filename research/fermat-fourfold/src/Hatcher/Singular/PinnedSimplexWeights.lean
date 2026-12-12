import Hatcher.Singular.StandardSimplexBoundaryHorn

namespace Hatcher.Simplex

theorem sum_pinned_weights {n : ℕ} (x : StandardSimplex n) : ∑ i, x.weights i = 1 := by
  simpa [Finsupp.sum_fintype] using x.total

end Hatcher.Simplex
