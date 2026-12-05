import SparsePartition.PartitionScheme

namespace SparsePartition

/-- Every color singles out one of the four active coordinates. -/
abbrev FourDecoder {d m : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (c : (Fin m → ℝ) → Fin d → Fin 4) : Prop := SparseDecoder 4 A c

abbrev FourGroupsFeasible (d m : ℕ) : Prop := SparseGroupsFeasible 4 d m

end SparsePartition
