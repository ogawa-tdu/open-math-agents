import HodgeFermatKoppelmanStokesDifferential
import HodgeFermatKoppelmanFrameAlgebra
import HodgeFermatMartinelliByParts

/-! Punctured-chart Stokes for the Leray kernel. The test support stays in
the regular locus, so the products of the kernel and the test extend globally
as compactly supported continuously differentiable functions. -/
namespace OMA.FermatFourfold.Pham.KoppelmanOff
open ResidueCharts Martinelli MeasureTheory Filter Set
open scoped Topology
noncomputable section
set_option maxRecDepth 4096

private theorem directionalWirtinger_cont {f : V → ℂ} (hf : ContDiff ℝ 1 f) (v : V) :
    Continuous (fun y => directionalWirtinger f y v) := by
  have hD (w : V) := (hf.continuous_fderiv one_ne_zero).clm_apply (continuous_const (y := w))
  exact ((hD v).add (continuous_const.mul (hD (Complex.I • v)))).div_const _

private theorem directionalWirtinger_compact {f : V → ℂ} (hf : HasCompactSupport f) (v : V) :
    HasCompactSupport (fun y => directionalWirtinger f y v) := by
  unfold directionalWirtinger
  simp only [div_eq_mul_inv]
  exact ((hf.fderiv_apply ℝ v).add ((hf.fderiv_apply ℝ (Complex.I • v)).mul_left
    (f := fun _ => Complex.I))).mul_right

private theorem integral_directionalWirtinger {f : V → ℂ} (hf : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) (v : V) : (∫ y, directionalWirtinger f y v) = 0 := by
  have hi (w : V) : Integrable (fun y => fderiv ℝ f y w) :=
    ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hc.fderiv_apply ℝ w)
  have h0 (w : V) : (∫ y, fderiv ℝ f y w) = 0 := by
    have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
      (f := fun _ : V => (1 : ℂ)) (g := f) (v := w)
      (by simp) (by simpa using hi w)
      (by simpa using hf.continuous.integrable_of_hasCompactSupport hc)
      (fun _ _ => differentiableAt_const _) (fun y _ => hf.differentiable one_ne_zero y)
    simpa using h
  unfold directionalWirtinger
  rw [integral_div, integral_add (hi _) ((hi _).const_mul _), integral_const_mul, h0, h0]
  simp

private theorem directionalWirtinger_mul {f g : V → ℂ} {y : V} (hf : DifferentiableAt ℝ f y)
    (hg : DifferentiableAt ℝ g y) (v : V) :
    directionalWirtinger (fun z => f z * g z) y v =
      g y * directionalWirtinger f y v + f y * directionalWirtinger g y v := by
  unfold directionalWirtinger
  rw [fderiv_fun_mul hf hg]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
  ring

private theorem compact_frame_stokes {f : Fin 4 → V → ℂ} {φ : V → ℂ}
    (hφ : ContDiff ℝ 1 φ) (hs : HasCompactSupport φ) (v : Fin 4 → V)
    (hf : ∀ y ∈ tsupport φ, ∀ i, ContDiffAt ℝ 1 (f i) y)
    (hdiv : ∀ y ∈ tsupport φ, ∑ i, directionalWirtinger (f i) y (v i) = 0) :
    (∑ i, ∫ y, f i y * directionalWirtinger φ y (v i)) = 0 := by
  let p (i : Fin 4) (y : V) := f i y * φ y
  have hc (i : Fin 4) : HasCompactSupport (p i) := hs.mul_left
  have hprod (i : Fin 4) : ContDiff ℝ 1 (p i) := by
    apply contDiff_iff_contDiffAt.mpr
    intro y
    by_cases hy : y ∈ tsupport φ
    · exact (hf y hy i).mul hφ.contDiffAt
    · apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with z hz
      simp [p,hz]
  have hi (i : Fin 4) : Integrable (fun y => f i y * directionalWirtinger φ y (v i)) := by
    apply Continuous.integrable_of_hasCompactSupport _ (directionalWirtinger_compact hs _).mul_left
    apply continuous_iff_continuousAt.mpr
    intro y
    by_cases hy : y ∈ tsupport φ
    · exact (hf y hy i).continuousAt.mul (directionalWirtinger_cont hφ _).continuousAt
    · apply (continuousAt_const (y := (0:ℂ))).congr_of_eventuallyEq
      filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hy] with z hz
      simp [directionalWirtinger,fderiv_of_notMem_tsupport ℝ hz]
  have hsum (y : V) : (∑ i, f i y * directionalWirtinger φ y (v i)) =
      ∑ i, directionalWirtinger (p i) y (v i) := by
    by_cases hy : y ∈ tsupport φ
    · simp only [p, directionalWirtinger_mul ((hf y hy _).differentiableAt one_ne_zero)
        (hφ.differentiable one_ne_zero y), Finset.sum_add_distrib, ← Finset.mul_sum, hdiv y hy,
        mul_zero,zero_add]
    · have hp (i : Fin 4) : y ∉ tsupport (p i) :=
        fun h => hy (tsupport_mul_subset_right h)
      simp [directionalWirtinger,fderiv_of_notMem_tsupport ℝ hy,fderiv_of_notMem_tsupport ℝ (hp _)]
  rw [← integral_finsetSum _ (fun i _ => hi i)]
  simp_rw [hsum]
  rw [integral_finsetSum _ (fun i _ => (directionalWirtinger_cont (hprod i) (v i)).integrable_of_hasCompactSupport
    (directionalWirtinger_compact (hc i) (v i)))]
  simp only [integral_directionalWirtinger (hprod _) (hc _), Finset.sum_const_zero]

theorem lerayChartForm_separated_stokes (A B : ProjectiveChart) {x : V} (hx : x ∈ A.target)
    (L : V ≃L[ℂ] V) {φ : V → ℂ} (hφ : ContDiff ℝ 1 φ) (hs : HasCompactSupport φ)
    (ht : tsupport φ ⊆ B.target) (hn : ∀ y ∈ tsupport φ, A.point x ≠ B.point y) :
    (∑ i, ∫ y : V, lerayChartForm A B x y (fluxTriple L i) *
      wirtinger (φ ∘ L.symm) (L y) i) = 0 := by
  let F := lerayChartForm A B x
  let e (i : Fin 4) : V := L.symm (Pi.single i 1)
  have hS {y : V} (hy : y ∈ tsupport φ) : ContDiffAt ℝ 1 F y :=
    (lerayChartForm_jointSmooth A B hx (ht hy) (hn _ hy)).comp y
      (contDiffAt_const.prodMk (contDiffAt_id (𝕜 := ℝ)))
  simp_rw [wirtinger_in_frame (hφ.differentiable one_ne_zero _) L]
  apply compact_frame_stokes hφ hs e
  · intro y hy i
    exact (ContinuousAlternatingMap.apply ℝ V ℂ (fluxTriple L i)).contDiff.contDiffAt.comp y (hS hy)
  · intro y hy
    have h := lerayChartForm_signed_divergence A B hx (ht hy) (hn _ hy) e
    rw [← h]
    apply Finset.sum_congr rfl
    intro i _
    have he : (fun z => F z (fluxTriple L i)) = fun z => (-1 : ℂ)^i.val * F z (i.removeNth e) :=
      funext fun z => fluxTriple_removeNth (F z) L i
    change directionalWirtinger (fun z => F z (fluxTriple L i)) y (e i) = _
    rw [he]
    have hD := ((hS hy).differentiableAt one_ne_zero).continuousAlternatingMap_apply_const (i.removeNth e)
    unfold directionalWirtinger
    rw [(hD.hasFDerivAt.const_mul ((-1 : ℂ)^i.val)).fderiv]
    change ((-1 : ℂ)^i.val * fderiv ℝ (fun z => F z (i.removeNth e)) y (e i) +
      Complex.I * ((-1 : ℂ)^i.val * fderiv ℝ (fun z => F z (i.removeNth e)) y (Complex.I • e i))) / 2 =
      (-1 : ℂ)^i.val * ((fderiv ℝ (fun z => F z (i.removeNth e)) y (e i) +
        Complex.I * fderiv ℝ (fun z => F z (i.removeNth e)) y (Complex.I • e i)) / 2)
    ring

theorem lerayChartForm_off_stokes (A : ProjectiveChart) {x : V} (hx : x ∈ A.target)
    (L : V ≃L[ℂ] V) {φ : V → ℂ} (hφ : ContDiff ℝ 1 φ) (hs : HasCompactSupport φ)
    (ht : tsupport φ ⊆ A.target \ {x}) :
    (∑ i, ∫ y : V, lerayChartForm A A x y (fluxTriple L i) *
      wirtinger (φ ∘ L.symm) (L y) i) = 0 := by
  apply lerayChartForm_separated_stokes A A hx L hφ hs (fun y hy => (ht hy).1)
  intro y hy he
  exact (ht hy).2 (by simpa [A.coord_point] using (congrArg A.coord he).symm)

end
end OMA.FermatFourfold.Pham.KoppelmanOff
