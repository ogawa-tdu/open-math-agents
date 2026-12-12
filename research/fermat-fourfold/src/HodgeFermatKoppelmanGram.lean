import HodgeFermatMartinelliAtlas
import HodgeFermatResidueMartinelli

/-! The Gram denominator of the projective Bochner–Martinelli kernel.
Its expression as the sum of the squares of the two-by-two minors also
controls the four free coordinates of an actual cubic chart. -/
namespace OMA.FermatFourfold.Pham.KoppelmanGram
open OMA.S_wp_hodge_conjecture ResidueCharts
noncomputable section

abbrev Six := Fin 6 → ℂ

def minor (w z : Six) (i j : Fin 6) : ℂ := w i * z j - w j * z i

def gram (w z : Six) : ℝ := (∑ i, ∑ j, ‖minor w z i j‖^2) / 2

theorem gram_complex (w z : Six) : (gram w z : ℂ) =
    (∑ i, w i * star (w i)) * (∑ i, z i * star (z i)) -
    (∑ i, w i * star (z i)) * (∑ i, z i * star (w i)) := by
  let p := fun i j => (w i * star (w i)) * (z j * star (z j))
  let q := fun i j => (w i * star (z i)) * (z j * star (w j))
  have h (i j : Fin 6) : ((‖minor w z i j‖^2 : ℝ) : ℂ) =
      p i j + p j i - q i j - q j i := by
    rw [Complex.sq_norm, Complex.normSq_eq_conj_mul_self]
    simp only [minor, p, q, ← Complex.star_def, star_sub, star_mul]
    ring
  unfold gram
  push_cast only [Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_ofNat]
  simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun i j => p j i), Finset.sum_comm (f := fun i j => q j i)]
  simp only [p, q, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

theorem gram_nonneg (w z : Six) : 0 ≤ gram w z := by unfold gram; positivity

theorem gram_pos {w z : Six} (hw : w ≠ 0) (hz : z ≠ 0) (hne : projPt w ≠ projPt z) :
    0 < gram w z := by
  by_contra! h
  have hminor (i j : Fin 6) : minor w z i j = 0 := by
    have h₁ := Finset.single_le_sum (f := fun j => ‖minor w z i j‖^2)
      (fun k _ => sq_nonneg _) (Finset.mem_univ j)
    have h₂ := Finset.single_le_sum (f := fun i => ∑ j, ‖minor w z i j‖^2)
      (fun k _ => Finset.sum_nonneg fun l _ => sq_nonneg _) (Finset.mem_univ i)
    unfold gram at h
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg (minor w z i j)])
  obtain ⟨i,hi⟩ : ∃ i, w i ≠ 0 := by simpa [funext_iff] using hw
  have he : z = (z i / w i) • w := by
    funext j
    change z j = z i / w i * w j
    field_simp
    simpa [minor, sub_eq_zero, mul_comm] using hminor i j
  have hc : z i / w i ≠ 0 := fun h => hz (by simpa [h] using he)
  exact hne ((OMA.ProjectorCells.projector_scale _ hc w).symm.trans (congrArg projPt he.symm))

theorem gram_affine_line (w v : Six) (c : ℂ) :
    gram w (w + c • v) = ‖c‖^2 * gram w v := by
  have h (i j : Fin 6) : minor w (w + c • v) i j = c * minor w v i j := by
    simp only [minor, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  simp only [gram, h, norm_mul, mul_pow, ← Finset.mul_sum]
  ring

theorem chart_lower_bound (A : ProjectiveChart) (x y : Martinelli.V) :
    Martinelli.radiusSq (y-x) ≤ 2 * gram (A.lift x) (A.lift y) := by
  let w := A.lift x
  let z := A.lift y
  have h₁ : (∑ j, ‖minor w z A.pivot j‖^2) ≤ ∑ i, ∑ j, ‖minor w z i j‖^2 :=
    Finset.single_le_sum (f := fun i => ∑ j, ‖minor w z i j‖^2)
      (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _) (Finset.mem_univ A.pivot)
  have h₂ : Martinelli.radiusSq (y - x) ≤ ∑ j, ‖minor w z A.pivot j‖^2 := by
    rw [Fin.sum_univ_succAbove _ A.pivot, Fin.sum_univ_succAbove _ A.solved]
    simp [Martinelli.radiusSq, minor, w, z, ProjectiveChart.lift, fill]
  unfold gram
  linarith

end
end OMA.FermatFourfold.Pham.KoppelmanGram
