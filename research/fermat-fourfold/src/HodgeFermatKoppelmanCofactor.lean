import HodgeFermatKoppelmanLeray
import HodgeFermatKoppelmanSingularity

/-! The normal-first graph frame reduces the five-row frozen numerator
to the determinant of four Leray covectors on the graph tangent space. -/
namespace OMA.FermatFourfold.Pham.KoppelmanLeray
open ResidueCharts KoppelmanOff Filter
open scoped Topology
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

theorem graph_tangent_pivot (A : ProjectiveChart) {x : Martinelli.V} (hx : x ∈ A.target)
    (v : Martinelli.V) : fderiv ℂ A.lift x v A.pivot = 0 := by
  let p : Homogeneous →L[ℂ] ℂ := ContinuousLinearMap.proj A.pivot
  have he : p ∘ A.lift = fun _ => 1 := by
    funext y
    simp [p, ProjectiveChart.lift, fill]
  have hd := p.hasFDerivAt.comp x ((A.hol.2.1 x hx).differentiableAt (A.hol.1.mem_nhds hx)).hasFDerivAt
  rw [he] at hd
  exact congrArg (fun L : Martinelli.V →L[ℂ] ℂ => L v) (hd.unique (hasFDerivAt_const 1 x))

theorem hefer_graph_tangent (A : ProjectiveChart) {x : Martinelli.V} (hx : x ∈ A.target)
    (v : Martinelli.V) :
    Hefer.Projective.weightedHefer (A.lift x) (A.lift x) (fderiv ℂ A.lift x v) = 0 := by
  have he : (fermatValue ∘ A.lift) =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [A.hol.1.mem_nhds hx] with y hy using chart_lift_zero A hy
  have hL := ((A.hol.2.1 x hx).differentiableAt (A.hol.1.mem_nhds hx)).hasFDerivAt
  have hd := (Hefer.diagonal_hasFDerivAt (A.lift x)).differentiableAt.hasFDerivAt.comp x hL
  have hc := hd.unique ((hasFDerivAt_const (0:ℂ) x).congr_of_eventuallyEq he)
  have h := Hefer.Projective.weightedHefer_diagonal (A.hol.2.2 x hx).1 (chart_lift_zero A hx)
    (fderiv ℂ A.lift x v)
  rw [show fderiv ℂ fermatValue (A.lift x) (fderiv ℂ A.lift x v) = 0 from
    congrArg (fun L : Martinelli.V →L[ℂ] ℂ => L v) hc] at h
  exact (mul_eq_zero.mp h).resolve_left Hefer.normalization_ne

private theorem affine_pairing (k : Fin 6) (L : Homogeneous →L[ℂ] ℂ) (v : Homogeneous) (hv : v k = 0) :
    ∑ j, affineRow k L j * v (k.succAbove j) = L v := by
  have h : (∑ i, v i • (Pi.single i 1 : Homogeneous)) = v := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  have he := congrArg L h
  rw [map_sum, Fin.sum_univ_succAbove _ k] at he
  simpa [affineRow, hv, mul_comm] using he

private theorem numerator_pairing (k : Fin 6) (w t v : Homogeneous) (hv : v k = 0) :
    ∑ j, affineNumerator k w t j * v (k.succAbove j) = polarizedGram w v t := by
  unfold polarizedGram dot
  rw [Fin.sum_univ_succAbove _ k]
  simp only [hv, mul_zero, zero_add, affineNumerator_apply]

/-- Multiplying by the source Leray factor exactly removes the normal
covector from the frozen determinant, with the free coordinates in chart order. -/
theorem residueFactor_frozen_determinant (A : ProjectiveChart) {x : Martinelli.V} (hx : x ∈ A.target)
    (t : Fin 4 → Homogeneous) :
    residueFactor A x * determinant (Fin.cons
      (affineRow A.pivot (Hefer.Projective.weightedHefer (A.lift x) (A.lift x)))
      (fun i => affineNumerator A.pivot (A.lift x) (t i))) =
      (Matrix.of (fun i j => polarizedGram (A.lift x) (fderiv ℂ A.lift x (Pi.single j 1)) (t i))).det := by
  let H := Hefer.Projective.weightedHefer (A.lift x) (A.lift x)
  let R : Matrix (Fin 5) (Fin 5) ℂ := Fin.cons (affineRow A.pivot H)
    (fun i => affineNumerator A.pivot (A.lift x) (t i))
  let M : Matrix (Fin 5) (Fin 5) ℂ := Matrix.of (Fin.cons
    (fun j => normal A x (A.pivot.succAbove j)) (graphRows A x))
  let B := R * M.transpose
  have hN : normal A x A.pivot = 0 := by simp [normal, Pi.single_eq_of_ne, Ne.symm (Fin.succAbove_ne _ _)]
  have h00 : B 0 0 = H (normal A x) := affine_pairing A.pivot H _ hN
  have h0 (i : Fin 4) : B 0 i.succ = 0 :=
    (affine_pairing A.pivot H _ (graph_tangent_pivot A hx (Pi.single i 1))).trans
      (hefer_graph_tangent A hx _)
  have hminor : B.submatrix Fin.succ Fin.succ = Matrix.of
      (fun i j => polarizedGram (A.lift x) (fderiv ℂ A.lift x (Pi.single j 1)) (t i)) := by
    ext i j
    exact numerator_pairing A.pivot (A.lift x) (t i) _ (graph_tangent_pivot A hx _)
  have hexp : B.det = B 0 0 * (B.submatrix Fin.succ Fin.succ).det := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
    simp [h0]
  change residueFactor A x * R.det = _
  rw [← hminor, ← residueFactor_graph A hx]
  change Hefer.normalization * M.det * R.det = _
  calc
    _ = Hefer.normalization * B.det := by simp [B, Matrix.det_mul, mul_assoc, mul_comm]
    _ = _ := by rw [hexp, h00, ← mul_assoc, hefer_normal A hx, one_mul]

end
end OMA.FermatFourfold.Pham.KoppelmanLeray
