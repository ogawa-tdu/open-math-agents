import HSPRegularPos

/-! Sum-of-squares formula and lower bound for the chart Gram matrix,
before twisting and independently of the choice of line metric. -/
noncomputable section
namespace OMA.HodgeKodaira.Pairing
open OMA.S_wp_hodge_conjecture OMA.FS OMA.FS.Projector OMA.HodgeLefschetz OMA.HodgeFiniteness
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace ContDiff
variable {n d : ℕ} {Y : Set (HSpace n)} {L B : HolLine Y d} {p : Finset (Patch L)}
variable (P : WeightedCover p) (C : ∀ i : ↥p, Chart i.val) (i j : ↥p)
variable {u : HChartSpace d}

def gramMass (x : HChartSpace d) (z : Fin d → ℂ) : ℝ :=
  ratio P C i j x * ∑ k, ‖∑ l, star (back C i j x k l) * z l‖ ^ 2

theorem gram_squares (x : HChartSpace d) (z : Fin d → ℂ) :
    (∑ r, (∑ l, gram P C i x r l * z l) * star (z r)) =
      ((∑ j : ↥p, gramMass P C i j x z : ℝ) : ℂ) := by
  let R (r l : Fin d) (j : ↥p) (k : Fin d) :=
    (ratio P C i j x : ℂ) * (back C i j x k r * star (back C i j x k l)) *
      z l * star (z r)
  have h (j : ↥p) (k : Fin d) :
      (∑ r, ∑ l, R r l j k) =
        (ratio P C i j x : ℂ) * ((‖∑ l, star (back C i j x k l) * z l‖ ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← Complex.star_def,star_sum,
      Finset.mul_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [star_mul,star_star,Finset.sum_mul,Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    unfold R
    ring
  calc
    _ = ∑ r, ∑ l, ∑ j, ∑ k, R r l j k := by
      simp only [gram,Finset.sum_mul,Finset.mul_sum,R]
    _ = ∑ r, ∑ j, ∑ l, ∑ k, R r l j k := Finset.sum_congr rfl fun r _ => Finset.sum_comm
    _ = ∑ j, ∑ r, ∑ l, ∑ k, R r l j k := Finset.sum_comm
    _ = ∑ j, ∑ r, ∑ k, ∑ l, R r l j k :=
      Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r _ => Finset.sum_comm
    _ = ∑ j, ∑ k, ∑ r, ∑ l, R r l j k := Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = _ := by simp only [h,gramMass,Complex.ofReal_sum,Complex.ofReal_mul,Finset.mul_sum]

theorem gram_lower (ha : u ∈ Active P i) (z : Fin d → ℂ) :
    P.ρ i (i.val.point u) * ∑ k, ‖z k‖ ^ 2 ≤
      (∑ r, (∑ l, gram P C i u r l * z l) * star (z r)).re := by
  have he (k : Fin d) : (∑ l, star (back C i i u k l) * z l) = z k := by
    rw [back_self P C i ha, Finset.sum_eq_single k]
    · simp [axis]
    · intro l _ h
      simp [axis,Pi.single_eq_of_ne h]
    · simp
  have hself : gramMass P C i i u z = P.ρ i (i.val.point u) * ∑ k, ‖z k‖ ^ 2 := by
    simp only [gramMass,ratio_self P C i ha,he]
  rw [← hself,gram_squares,Complex.ofReal_re]
  exact Finset.single_le_sum (f := fun j => gramMass P C i j u z) (fun j _ =>
    mul_nonneg (ratio_nn P C i j u) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    (Finset.mem_univ i)

theorem gram_pos (ha : u ∈ Active P i) {z : Fin d → ℂ} (hz : z ≠ 0) :
    0 < (∑ r, (∑ l, gram P C i u r l * z l) * star (z r)).re := by
  obtain ⟨k,hk⟩ := Function.ne_iff.mp hz
  have h : 0 < ‖z k‖ ^ 2 := pow_pos (norm_pos_iff.mpr hk) _
  exact (mul_pos ha.2 (h.trans_le (Finset.single_le_sum (f := fun j => ‖z j‖ ^ 2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ k)))).trans_le (gram_lower P C i ha z)

def gramMatrix (x : HChartSpace d) : Matrix (Fin d) (Fin d) ℂ := Matrix.of (gram P C i x)

theorem gram_unit (ha : u ∈ Active P i) : IsUnit (gramMatrix P C i u) := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro z w eq
  by_contra ne
  have h := gram_pos P C i ha (sub_ne_zero.mpr ne)
  have hz : (gramMatrix P C i u).mulVec (z - w) = 0 := by
    rw [Matrix.mulVec_sub,eq,sub_self]
  have he (r) : (∑ l, gram P C i u r l * (z - w) l) = 0 := congrFun hz r
  simp only [he,zero_mul,Finset.sum_const_zero,Complex.zero_re,lt_self_iff_false] at h

theorem gram_det_ne (ha : u ∈ Active P i) : (gramMatrix P C i u).det ≠ 0 := by
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det]
  exact gram_unit P C i ha

end OMA.HodgeKodaira.Pairing
