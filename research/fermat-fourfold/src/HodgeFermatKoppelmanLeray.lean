import HodgeFermatKoppelmanHefer
import HodgeFermatMartinelliAtlas

/-! The source normal in a graph chart of the cubic. Inserting this normal
in the affine five-volume fixes the sign of the local Leray coefficient. -/
namespace OMA.FermatFourfold.Pham.KoppelmanLeray
open ResidueCharts OMA.S_wp_hodge_conjecture
noncomputable section

theorem chart_lift_zero (A : ProjectiveChart) {x : Fin 4 → ℂ} (hx : x ∈ A.target) :
    fermatValue (A.lift x) = 0 := by
  obtain ⟨w,hw,he,hF⟩ := (A.hol.2.2 x hx).2
  obtain ⟨r,hr⟩ := OMA.HodgeFourCycles.scalar_multiple_of_projPt_eq hw he.symm
  simp only [hr,fermatValue, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, hF, mul_zero]

def solvedValue (A : ProjectiveChart) (x : Fin 4 → ℂ) : ℂ :=
  A.lift x (A.pivot.succAbove A.solved)

theorem solvedValue_ne (A : ProjectiveChart) {x : Fin 4 → ℂ} (hx : x ∈ A.target) :
    solvedValue A x ≠ 0 := by
  let Q := cubeChart A.branch A.branch_ne
  have h : (Q.symm (rhs x))^3 = rhs x := Q.right_inv hx.1
  have hn : Q.symm (rhs x) ≠ 0 := fun he => hx.2 (by simpa [he] using h.symm)
  simpa [solvedValue, ProjectiveChart.lift, fill, Q] using hn

def normal (A : ProjectiveChart) (x : Fin 4 → ℂ) : Fin 6 → ℂ :=
  Pi.single (A.pivot.succAbove A.solved) (3 * (solvedValue A x)^2)⁻¹

theorem hefer_normal (A : ProjectiveChart) {x : Fin 4 → ℂ} (hx : x ∈ A.target) :
    Hefer.normalization * Hefer.Projective.weightedHefer (A.lift x) (A.lift x) (normal A x) = 1 := by
  rw [Hefer.Projective.weightedHefer_diagonal (A.hol.2.2 x hx).1 (chart_lift_zero A hx),
    ← Hefer.diagonal_derivative]
  simp only [_root_.smul_apply, smul_eq_mul, Hefer.oneForm_apply, ← mul_assoc,
    mul_inv_cancel₀ Hefer.normalization_ne, one_mul]
  rw [Finset.sum_eq_single (A.pivot.succAbove A.solved)]
  · have hn := solvedValue_ne A hx
    simp only [normal, Hefer.numerator, Pi.single_eq_same]
    change ((solvedValue A x)^2 + solvedValue A x * solvedValue A x + (solvedValue A x)^2) *
      (3 * (solvedValue A x)^2)⁻¹ = 1
    field_simp [hn]
    ring
  · intro j _ hj
    simp [normal, Pi.single_eq_of_ne hj]
  · simp

/-- The row of the normal comes first, followed by the four graph
derivatives in free-coordinate order. The solved row components are arbitrary. -/
theorem graph_normal_det (j : Fin 5) (c : ℂ) (D : Fin 4 → Fin 5 → ℂ)
    (hD : ∀ i l, D i (j.succAbove l) = (1 : Matrix (Fin 4) (Fin 4) ℂ) i l) :
    (Matrix.of (Fin.cons (Pi.single j c) D)).det = (-1 : ℂ)^j.val * c := by
  rw [Matrix.det_succ_row_zero, Finset.sum_eq_single j]
  · have hs : (Matrix.of (Fin.cons (Pi.single j c) D)).submatrix Fin.succ j.succAbove = 1 := by
      ext i l
      exact hD i l
    simp [hs]
  · intro i _ hi
    simp [Pi.single_eq_of_ne hi]
  · simp

def residueFactor (A : ProjectiveChart) (x : Fin 4 → ℂ) : ℂ :=
  (-1 : ℂ)^A.solved.val * Hefer.normalization / (3 * (solvedValue A x)^2)

def graphRows (A : ProjectiveChart) (x : Fin 4 → ℂ) (i : Fin 4) (j : Fin 5) : ℂ :=
  fderiv ℂ A.lift x (Pi.single i 1) (A.pivot.succAbove j)

/-- Contract the standard affine five-volume with the normal for which
dF(N)=1, then evaluate on the four actual graph derivatives. -/
theorem residueFactor_graph (A : ProjectiveChart) {x : Fin 4 → ℂ} (hx : x ∈ A.target) :
    Hefer.normalization * (Matrix.of (Fin.cons
      (fun j : Fin 5 => normal A x (A.pivot.succAbove j)) (graphRows A x))).det =
      residueFactor A x := by
  have hN : (fun j : Fin 5 => normal A x (A.pivot.succAbove j)) =
      Pi.single A.solved (3 * (solvedValue A x)^2)⁻¹ := by
    funext j
    by_cases hj : j = A.solved
    · subst j; simp [normal]
    · simp [normal, Pi.single_eq_of_ne hj, Pi.single_eq_of_ne (A.pivot.succAbove_right_injective.ne hj)]
  rw [hN, graph_normal_det]
  · unfold residueFactor
    ring
  · intro i l
    let k := A.pivot.succAbove (A.solved.succAbove l)
    let p : (Fin 6 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj k
    let q : (Fin 4 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj l
    have he : p ∘ A.lift = q := by funext y; simp [p, k, q, ProjectiveChart.lift, fill]
    have hd := p.hasFDerivAt.comp x
      ((A.hol.2.1 x hx).differentiableAt (A.hol.1.mem_nhds hx)).hasFDerivAt
    rw [he] at hd
    have hv := congrArg (fun L : (Fin 4 → ℂ) →L[ℂ] ℂ => L (Pi.single i 1))
      (hd.unique q.hasFDerivAt)
    simpa [graphRows, p, q, k, Matrix.one_apply, Pi.single_apply, eq_comm] using hv

theorem residueFactor_ne (A : ProjectiveChart) {x : Fin 4 → ℂ} (hx : x ∈ A.target) :
    residueFactor A x ≠ 0 :=
  div_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) Hefer.normalization_ne)
    (mul_ne_zero (by norm_num) (pow_ne_zero _ (solvedValue_ne A hx)))

end
end OMA.FermatFourfold.Pham.KoppelmanLeray
