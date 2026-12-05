import SparsePartition.Basic

namespace SparsePartition

/-- The three rows measure the zeroth, first, and second moments of the signal. -/
def momentColumns {d : ℕ} (i : Fin d) (t : Fin 3) : ℝ :=
  if t = 0 then 1 else if t = 1 then i.val else (i.val : ℝ) ^ 2

/-- On a candidate pair, the sign of this expression tells which endpoint
has the smaller coordinate. It is defined on every observation and coordinate. -/
noncomputable def momentColor {d : ℕ} (y : Fin 3 → ℝ) (i : Fin d) : Bool :=
  let p : ℝ := i.val
  decide (0 < (y 1 - p * y 0) * (y 2 - 2 * p * y 1 + p ^ 2 * y 0))

private theorem coord_ne {d : ℕ} {i j : Fin d} (h : i ≠ j) :
    (i.val : ℝ) ≠ (j.val : ℝ) := by
  intro h'
  apply h
  apply Fin.ext
  exact_mod_cast h'

/-- The test at the first endpoint factors as a strictly positive square
times the signed distance to the second endpoint. -/
private theorem moment_sign (p q a b : ℝ) (hpq : p ≠ q) (hb : b ≠ 0) :
    0 < (a * p + b * q - p * (a + b)) *
      (a * p ^ 2 + b * q ^ 2 - 2 * p * (a * p + b * q) + p ^ 2 * (a + b))
      ↔ p < q := by
  have hfactor :
      (a * p + b * q - p * (a + b)) *
          (a * p ^ 2 + b * q ^ 2 - 2 * p * (a * p + b * q) + p ^ 2 * (a + b))
        = (b * (q - p)) ^ 2 * (q - p) := by ring
  rw [hfactor]
  have hpos : 0 < (b * (q - p)) ^ 2 :=
    sq_pos_of_ne_zero (mul_ne_zero hb (sub_ne_zero.mpr hpq.symm))
  constructor
  · intro h
    by_contra! hle
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hpos.le (sub_nonpos.mpr hle))) h
  · intro h
    exact mul_pos hpos (sub_pos.mpr h)

/-- On the occupied pair the color at the first endpoint is exactly the
truth value of the comparison of the two coordinate indices. -/
theorem momentColor_at_first {d : ℕ} (i j : Fin d) (a b : ℝ)
    (hij : i ≠ j) (hb : b ≠ 0) :
    momentColor (obs momentColumns i j a b) i =
      decide ((i.val : ℝ) < (j.val : ℝ)) := by
  let p : ℝ := i.val
  let q : ℝ := j.val
  change decide (0 < (a * p + b * q - p * (a * 1 + b * 1)) *
    (a * p ^ 2 + b * q ^ 2 - 2 * p * (a * p + b * q) + p ^ 2 * (a * 1 + b * 1))) =
    decide (p < q)
  simp only [mul_one, moment_sign p q a b (coord_ne hij) hb]

/-- A fixed three-row matrix and a single decoder work for all signals
with exactly two nonzero entries, in every finite signal dimension. -/
theorem feasible_three (d : ℕ) : Feasible d 3 := by
  refine ⟨momentColumns, momentColor, ?_⟩
  intro i j a b hij ha hb
  have hswap : obs momentColumns i j a b = obs momentColumns j i b a := by
    funext t
    exact add_comm _ _
  rw [momentColor_at_first i j a b hij hb, hswap, momentColor_at_first j i b a hij.symm ha]
  rcases lt_or_gt_of_ne (coord_ne hij) with h | h
  · simp [h, not_lt_of_gt h]
  · simp [h, not_lt_of_gt h]

end SparsePartition
