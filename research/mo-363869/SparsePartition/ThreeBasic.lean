import SparsePartition.PartitionScheme

namespace SparsePartition

/-- Every color singles out one of the three active coordinates. -/
abbrev ThreeDecoder {d m : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (c : (Fin m → ℝ) → Fin d → Fin 3) : Prop := SparseDecoder 3 A c

abbrev ThreeGroupsFeasible (d m : ℕ) : Prop := SparseGroupsFeasible 3 d m

end SparsePartition
