import HodgeFermatKoppelmanLerayLimit
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! The annular cutoff flux of the genuine chart kernel. Tangent directions
are evaluated in the Gram frame, with the ordered complementary triples
chosen so that inserting a radial vector returns its corresponding component. -/
namespace OMA.FermatFourfold.Pham.KoppelmanOff
open ResidueCharts KoppelmanGram Martinelli MeasureTheory Filter
open scoped Topology
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

private def complementIndex : Fin 4 → Fin 3 → Fin 4 :=
  ![![1,2,3], ![0,3,2], ![0,1,3], ![0,2,1]]

def fluxTriple (L : V ≃L[ℂ] V) (i : Fin 4) (j : Fin 3) : V :=
  L.symm (Pi.single (complementIndex i j) 1)

private theorem coordinate_det (v : V) (i : Fin 4) :
    (Matrix.of (Fin.cons v (fun j => (Pi.single (complementIndex i j) 1 : V)))).det = v i := by
  let minorZ (k j : Fin 4) : Matrix (Fin 3) (Fin 3) ℤ :=
    fun p q => if j.succAbove q = complementIndex k p then 1 else 0
  have hz : ∀ k j : Fin 4, (-1 : ℤ)^j.val * (minorZ k j).det = if j = k then 1 else 0 := by
    simp only [Matrix.det_fin_three]
    decide
  let R : Matrix (Fin 4) (Fin 4) ℂ := Fin.cons v (fun j => Pi.single (complementIndex i j) 1)
  have hc (j : Fin 4) : (-1 : ℂ)^j.val * (R.submatrix Fin.succ j.succAbove).det =
      if j = i then 1 else 0 := by
    have he : R.submatrix Fin.succ j.succAbove = (Int.castRingHom ℂ).mapMatrix (minorZ i j) := by
      ext p q
      change (Pi.single (complementIndex i p) 1 : V) (j.succAbove q) =
        ((if j.succAbove q = complementIndex i p then 1 else 0 : ℤ) : ℂ)
      by_cases h : j.succAbove q = complementIndex i p <;> simp [h]
    rw [he, ← RingHom.map_det]
    have h := congrArg (Int.castRingHom ℂ) (hz i j)
    simpa [apply_ite] using h
  change R.det = _
  rw [Matrix.det_succ_row_zero]
  calc
    _ = ∑ j, v j * (if j = i then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [← hc j]
      change _ * v j * _ = _
      ring
    _ = _ := by simp

private theorem fluxTriple_det (L : V ≃L[ℂ] V) (i : Fin 4) (v : V) :
    L.toContinuousLinearMap.det * (Matrix.of (Fin.cons v (fluxTriple L i))).det = L v i := by
  let D := TopCoefficient.volume.toAlternatingMap
  let e := Pi.basisFun ℂ (Fin 4)
  let rows : Fin 4 → V := Fin.cons v (fluxTriple L i)
  have hL : D (L.toLinearEquiv.toLinearMap ∘ rows) = L.toContinuousLinearMap.det * D rows := by
    rw [D.eq_smul_basis_det e]
    simp only [AlternatingMap.smul_apply, smul_eq_mul, e.det_comp]
    change _ = LinearMap.det L.toLinearEquiv.toLinearMap * _
    ring
  have hrows : L.toLinearEquiv.toLinearMap ∘ rows =
      Fin.cons (L v) (fun j => (Pi.single (complementIndex i j) 1 : V)) := by
    funext j
    induction j using Fin.cases <;> simp [rows,fluxTriple]
  rw [hrows] at hL
  change (Matrix.of (Fin.cons (L v) (fun j => (Pi.single (complementIndex i j) 1 : V)))).det =
    L.toContinuousLinearMap.det * (Matrix.of rows).det at hL
  rw [coordinate_det (L v) i] at hL
  exact hL.symm

/-- For a compact C¹ cutoff whose derivative is supported on the annulus,
the normalized flux of the rescaled projective chart kernel tends to its value
at the center. The derivative is evaluated in the frozen complex Gram frame. -/
theorem lerayChartForm_cutoff_flux (A : ProjectiveChart) {x : V} (hx : x ∈ A.target)
    {φ : V → ℂ} (hφ : ContDiff ℝ 1 φ) (hs : HasCompactSupport φ)
    (hcut : ∀ v ∉ unitAnnulus, ∀ i, wirtinger (φ ∘ (tangentFrame A hx).symm)
      (tangentFrame A hx v) i = 0) :
    let L := tangentFrame A hx
    Tendsto (fun t : ℂ => ∑ i, ∫ v in unitAnnulus,
      ((star L.toContinuousLinearMap.det / (Real.pi : ℂ)^4) * wirtinger (φ ∘ L.symm) (L v) i) *
      (((‖t‖ : ℂ)^8 / star t) * lerayChartForm A A x (x+t • v) (fluxTriple L i)))
      (𝓝[≠] 0) (𝓝 (φ 0)) := by
  let L := tangentFrame A hx
  let J := frameJacobian L
  let G (v : V) : ℂ := gram (A.lift x) (fderiv ℂ A.lift x v)
  let P (i : Fin 4) (v : V) := wirtinger (φ ∘ L.symm) (L v) i
  let ψ (i : Fin 4) (v : V) := (star L.toContinuousLinearMap.det / (Real.pi : ℂ)^4) * P i v
  have hC (i : Fin 4) : ContinuousOn (ψ i) unitAnnulus :=
    (continuous_const.mul ((wirtinger_continuous
      (hφ.comp (L.symm.toContinuousLinearMap.restrictScalars ℝ).contDiff) i).comp L.continuous)).continuousOn
  have hi (i : Fin 4) := lerayChartForm_annulus_limit A hx (fluxTriple L i) (hC i)
  have he (i : Fin 4) (v : V) : ψ i v * ((-6 * (J : ℂ) *
      star (Matrix.of (Fin.cons v (fluxTriple L i))).det) / (G v)^4) =
      (-(6 / (Real.pi : ℂ)^4)) * (J • ((star (L v i) / (G v)^4) * P i v)) := by
    have h := congrArg star (fluxTriple_det L i v)
    rw [star_mul] at h
    simp only [ψ, Complex.real_smul]
    rw [← h]
    ring
  have hint (i : Fin 4) :
      (∫ v in unitAnnulus, ψ i v * ((-6 * (J : ℂ) *
        star (Matrix.of (Fin.cons v (fluxTriple L i))).det) / (G v)^4)) =
      (-(6 / (Real.pi : ℂ)^4)) * ∫ v : V, J • ((star (L v i) / (G v)^4) * P i v) := by
    simp_rw [he]
    rw [integral_const_mul]
    congr 1
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro v hv
    simp [P, hcut v hv i, L]
  have hlim := tendsto_finsetSum Finset.univ fun i _ => hi i
  have hsum : (∑ i, ∫ v in unitAnnulus, ψ i v * ((-6 * (J : ℂ) *
      star (Matrix.of (Fin.cons v (fluxTriple L i))).det) / (G v)^4)) = φ 0 := by
    simp_rw [hint]
    rw [← Finset.mul_sum]
    exact frozen_singular_diagonal A hx hφ hs
  rw [← hsum]
  exact hlim

/-- A smooth cutoff equal to one near the center gives a unit flux in every
graph chart. The cutoff itself is independent of the tangent frame. -/
theorem exists_unit_leray_flux (A : ProjectiveChart) {x : V} (hx : x ∈ A.target) :
    let L := tangentFrame A hx
    ∃ φ : V → ℂ, ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ φ 0 = 1 ∧
      Tendsto (fun t : ℂ => ∑ i, ∫ v in unitAnnulus,
        ((star L.toContinuousLinearMap.det / (Real.pi : ℂ)^4) * wirtinger (φ ∘ L.symm) (L v) i) *
        (((‖t‖ : ℂ)^8 / star t) * lerayChartForm A A x (x+t • v) (fluxTriple L i)))
        (𝓝[≠] 0) (𝓝 1) := by
  let b : ContDiffBump (0 : V) := ⟨1,2, by norm_num, by norm_num⟩
  let φ (v : V) : ℂ := b v
  let L := tangentFrame A hx
  have hc : ContDiff ℝ 1 φ := Complex.ofRealCLM.contDiff.comp b.contDiff
  have hs : HasCompactSupport φ := b.hasCompactSupport.comp_left Complex.ofReal_zero
  have h0 : φ 0 = 1 := by simp [φ, b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)]
  refine ⟨φ,hc,hs,h0,?_⟩
  rw [← h0]
  apply lerayChartForm_cutoff_flux A hx hc hs
  intro v hv i
  have he : ∃ c : ℂ, φ =ᶠ[𝓝 v] fun _ => c := by
    by_cases h : v ∈ Metric.closedBall (0:V) 2
    · have hv' : v ∈ Metric.ball (0:V) b.rIn :=
        by_contra fun hn => hv ⟨h,hn⟩
      refine ⟨1,?_⟩
      filter_upwards [b.eventuallyEq_one_of_mem_ball hv'] with z hz
      simp [φ, hz]
    · refine ⟨0,?_⟩
      filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds h] with z hz
      have hdist : 2 < dist z (0:V) := lt_of_not_ge hz
      simp [φ, b.zero_of_le_dist hdist.le]
  obtain ⟨c,he⟩ := he
  have ht : Tendsto L.symm (𝓝 (L v)) (𝓝 v) := by
    simpa only [L.symm_apply_apply] using (L.symm.continuous.continuousAt (x := L v)).tendsto
  have hd := (he.comp_tendsto ht).fderiv_eq (𝕜 := ℝ)
  change fderiv ℝ (φ ∘ L.symm) (L v) = fderiv ℝ (fun _ : V => c) (L v) at hd
  change wirtinger (φ ∘ L.symm) (L v) i = 0
  simp [wirtinger, hd]

end
end OMA.FermatFourfold.Pham.KoppelmanOff
