import SparsePartition.GeneralMinimum
import SparsePartition.GeneralOddDichotomy
import SparsePartition.GeneralOddPattern
import SparsePartition.GeneralOddZero

namespace SparsePartition

/-- At the floor of 3k/2, three supports either conflict on the independent
columns or conflict through two unobserved coordinates. -/
theorem odd_floor_impossible {p d : ℕ} (hp : 2 ≤ p) (hd : 3*p+4 ≤ d)
    (hex : ¬ (p = 2 ∧ d = 10)) : ¬ SparseGroupsFeasible (2*p+1) d (3*p+1) := by
  rintro ⟨A,c,hc⟩
  have clean (h : Fin d → ℝ) (hz : A.mulVec h = 0) (h3 : 3 ≤ (supportFin h).card)
      (htop : (supportFin h).card ≤ 3*p+1) : False := by
    by_cases hs : (supportFin h).card ≤ (2*p+1)+1
    · exact sparse_fiber_obstruction (by omega) A c h hz h3 hs hc
    · exact sparse_kernel_block_obstruction A c h hz (by omega) (by omega) hc
  have exclude (e : Fin (3*p+3) ↪ Fin d) (hfull : ∀ f : Fin (3*p+1) ↪ Fin (3*p+3),
      Function.Injective (((A.submatrix id e).submatrix id f).mulVec)) : False :=
    odd_full_spark_impossible hp (A.submatrix id e) _ hfull (decoder_restrict_embedding A c hc e)
  by_cases hlong : 3*p+5 ≤ d
  · obtain ⟨e,he⟩ := exists_clean_submatrix (by omega) hlong A clean
    exact exclude e he
  · rcases clean_or_two_zero_columns (by omega) hd A clean with ⟨e,he⟩ | ⟨i,j,e,hij,hi,hj,he,hf⟩
    · exact exclude e he
    · exact odd_two_zero_obstruction (by omega) A c i j e hij hi hj he hf hc

/-- Outside the isolated five-active, ten-coordinate case the ceiling is
sharp in the long range, and observing all but two coordinates is sharp below it. -/
theorem partitionNumber_odd {p d : ℕ} (hp : 2 ≤ p) (hd : 2*p+1 < d)
    (hex : ¬ (p = 2 ∧ d = 10)) :
    partitionNumber (2*p+1) d = min (d-2) (3*p+2) := by
  obtain ⟨lo,hi⟩ := partitionNumber_bounds (k := 2*p+1) (by omega) hd
  rw [show 3*(2*p+1)/2 = 3*p+1 by omega] at lo
  rw [show (3*(2*p+1)+1)/2 = 3*p+2 by omega] at hi
  apply le_antisymm hi
  by_cases short : d-2 ≤ 3*p+1
  · omega
  · have scheme := (partitionNumber_isLeast (d := d) (by omega : 0 < 2*p+1)).1
    have needed : 3*p+2 ≤ partitionNumber (2*p+1) d := by
      by_contra! h
      exact odd_floor_impossible hp (by omega) hex (sparse_extra_rows (by omega) scheme)
    exact (min_le_right _ _).trans needed

end SparsePartition
