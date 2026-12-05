import SparsePartition.Classification

#print axioms SparsePartition.partitionNumber_classification
#print axioms SparsePartition.sparse_feasible_classification

example : SparsePartition.partitionNumber 2 4 = 2 := by
  rw [SparsePartition.partitionNumber_classification (by decide : 0 < 2)]
  decide

example : SparsePartition.partitionNumber 5 10 = 7 := by
  rw [SparsePartition.partitionNumber_classification (by decide : 0 < 5)]
  decide
