import HodgeFermatKoppelmanCutoffError

/-! The angular residue in the original cubic chart coordinates. The
contraction of a Wirtinger covector with the radial vector is unchanged
in the tangent Gram frame. -/
namespace OMA.FermatFourfold.Pham.KoppelmanOff
open ResidueCharts KoppelmanGram Martinelli MeasureTheory Filter Set
open scoped Topology
noncomputable section
set_option maxRecDepth 4096

private def axis (i : Fin 4) : V := Pi.single i 1

private theorem axis_I (i : Fin 4) : Complex.I • axis i = Pi.single i Complex.I := by
  ext j
  by_cases h : j = i <;> simp [axis,h]

private theorem sum_axes (v : V) : ∑ i, v i • axis i = v := by
  ext j
  simp [axis, Finset.sum_apply, Pi.single_apply]

private theorem eval_in_frame (L : V ≃L[ℂ] V) {φ : V → ℂ} {p : V}
    (hφ : DifferentiableAt ℝ φ p) {P : V →L[ℂ] ℂ}
    (hP : ∀ u, star (P u) =
      (fderiv ℝ φ p u + Complex.I * fderiv ℝ φ p (Complex.I • u)) / 2) (i : Fin 4) :
    wirtinger (φ ∘ L.symm) (L p) i = star (P (L.symm (axis i))) := by
  have hφ' : HasFDerivAt φ (fderiv ℝ φ p) (L.symm (L p)) := by
    simpa only [L.symm_apply_apply] using hφ.hasFDerivAt
  have hD := hφ'.comp (L p) (L.symm.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt
  change HasFDerivAt (φ ∘ L.symm) _ (L p) at hD
  rw [wirtinger,hP,hD.fderiv,← axis_I]
  change (_ + Complex.I * fderiv ℝ φ p (L.symm (Complex.I • axis i))) / 2 = _
  rw [map_smul]
  rfl

/-- Contraction in a complex coordinate frame, at any base point and along
any tangent vector. The frame may be nonunitary. -/
theorem wirtinger_frame_contraction (L : V ≃L[ℂ] V) {φ : V → ℂ} {p : V}
    (hφ : DifferentiableAt ℝ φ p) (v : V) :
    (∑ i, star (L v i) * wirtinger (φ ∘ L.symm) (L p) i) =
      ∑ i, star (v i) * wirtinger φ p i := by
  obtain ⟨P,hP⟩ := exists_conjugate_wirtinger_direction (fderiv ℝ φ p)
  have he (i : Fin 4) : wirtinger φ p i = star (P (axis i)) := by
    rw [hP,axis_I]
    rfl
  have eval (F : V →L[ℂ] ℂ) (a : V) :
      (∑ i, star (a i) * star (F (axis i))) = star (F a) := by
    have h := congrArg (fun u => star (F u)) (sum_axes a)
    simpa [star_sum,star_mul,mul_comm] using h
  simp_rw [eval_in_frame L hφ hP,he]
  exact (eval (P.comp L.symm.toContinuousLinearMap) (L v)).trans
    (by change star (P (L.symm (L v))) = _; rw [L.symm_apply_apply]; exact (eval P v).symm)

theorem wirtinger_frame_vanish (L : V ≃L[ℂ] V) {φ : V → ℂ} {p : V}
    (hφ : DifferentiableAt ℝ φ p) (hz : ∀ i, wirtinger φ p i = 0) (i : Fin 4) :
    wirtinger (φ ∘ L.symm) (L p) i = 0 := by
  have h := wirtinger_frame_contraction L hφ (L.symm (axis i))
  simpa [axis, Pi.single_apply, hz] using h

private theorem gram_continuous_on_annulus (A : ProjectiveChart) {x : V} (hx : x ∈ A.target) :
    Continuous (fun v : V => (gram (A.lift x) (fderiv ℂ A.lift x v) : ℂ)) ∧
    ∀ v ∈ unitAnnulus, (gram (A.lift x) (fderiv ℂ A.lift x v) : ℂ) ≠ 0 := by
  constructor
  · exact Complex.continuous_ofReal.comp ((gram_continuous _).comp (fderiv ℂ A.lift x).continuous)
  · intro v hv
    have hv' : v ≠ 0 := by
      intro he
      exact hv.2 (by simp [he, Metric.mem_ball])
    have hp := radiusSq_pos hv'
    have h := tangent_gram_lower_bound A hx v
    exact Complex.ofReal_ne_zero.mpr (by linarith)

/-- The scalar frozen density evaluated using complementary triples in the
original chart recovers the cutoff value at the center. -/
private theorem frozen_standard_annulus (A : ProjectiveChart) {x : V} (hx : x ∈ A.target)
    {φ : V → ℂ} (hφ : ContDiff ℝ 1 φ) (hs : HasCompactSupport φ)
    (hcut : ∀ v ∉ unitAnnulus, ∀ i, wirtinger φ v i = 0) :
    let L := tangentFrame A hx
    let G (v : V) : ℂ := gram (A.lift x) (fderiv ℂ A.lift x v)
    let J : ℂ := frameJacobian L;
    -(6 / (Real.pi : ℂ)^4) * (∑ i, ∫ v in unitAnnulus,
      J * (star (v i) / G v ^ 4 * wirtinger φ v i)) = φ 0 := by
  let L := tangentFrame A hx
  let G (v : V) : ℂ := gram (A.lift x) (fderiv ℂ A.lift x v)
  let J : ℂ := frameJacobian L
  let P (i : Fin 4) (v : V) := J * (star (v i) / (G v)^4 * wirtinger φ v i)
  let Q (i : Fin 4) (v : V) := J * (star (L v i) / (G v)^4 * wirtinger (φ ∘ L.symm) (L v) i)
  obtain ⟨hG,hG0⟩ := gram_continuous_on_annulus A hx
  have hA : IsCompact unitAnnulus := (isCompact_closedBall (0:V) 2).diff Metric.isOpen_ball
  have hin {F : V → V} (hF : Continuous F) {g : V → ℂ} (hg : ContDiff ℝ 1 g) (i : Fin 4) :
      IntegrableOn (fun v => J * (star (F v i) / (G v)^4 * wirtinger g (F v) i)) unitAnnulus := by
    apply ContinuousOn.integrableOn_compact hA
    exact continuousOn_const.mul (((continuous_apply i |>.comp hF).star.continuousOn.div
      (hG.pow 4).continuousOn (fun v hv => pow_ne_zero _ (hG0 v hv))).mul
      ((wirtinger_continuous hg i).comp hF).continuousOn)
  have hQl := hφ.comp (L.symm.toContinuousLinearMap.restrictScalars ℝ).contDiff
  have hq (i : Fin 4) : ∫ v in unitAnnulus, Q i v = ∫ v : V, Q i v := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro v hv
    simp [Q,wirtinger_frame_vanish L (hφ.differentiable one_ne_zero v) (hcut v hv) i]
  have hsum : (∑ i, ∫ v in unitAnnulus, P i v) = ∑ i, ∫ v : V, Q i v := by
    simp_rw [← hq]
    have hP (i : Fin 4) : IntegrableOn (P i) unitAnnulus := hin continuous_id hφ i
    have hQ (i : Fin 4) : IntegrableOn (Q i) unitAnnulus := hin L.continuous hQl i
    rw [← integral_finsetSum Finset.univ fun i _ => hP i,
      ← integral_finsetSum Finset.univ fun i _ => hQ i]
    apply setIntegral_congr_fun hA.measurableSet
    intro v _
    have extract (a b : ℂ) : J * (a / (G v)^4 * b) = (J / (G v)^4) * (a*b) := by ring
    simp only [P, Q, extract, ← Finset.mul_sum]
    rw [wirtinger_frame_contraction L (hφ.differentiable one_ne_zero v) v]
  change _ * (∑ i, ∫ v in unitAnnulus, P i v) = _
  rw [hsum]
  simpa only [Q,G,J,L,Complex.real_smul] using frozen_singular_diagonal A hx hφ hs

theorem standard_cutoff_flux (A : ProjectiveChart) {x : V} (hx : x ∈ A.target)
    {φ : V → ℂ} (hφ : ContDiff ℝ 1 φ) (hs : HasCompactSupport φ)
    (hcut : ∀ v ∉ unitAnnulus, ∀ i, wirtinger φ v i = 0) :
    Tendsto (fun t : ℂ => ∑ i, ∫ v in unitAnnulus,
      (wirtinger φ v i / (Real.pi : ℂ)^4) * (((‖t‖ : ℂ)^8 / star t) *
        lerayChartForm A A x (x+t • v) (fluxTriple (ContinuousLinearEquiv.refl ℂ V) i)))
      (𝓝[≠] 0) (𝓝 (φ 0)) := by
  let E := ContinuousLinearEquiv.refl ℂ V
  let J : ℂ := frameJacobian (tangentFrame A hx)
  let G (v : V) : ℂ := gram (A.lift x) (fderiv ℂ A.lift x v)
  have hd (v : V) (i : Fin 4) : (Matrix.of (Fin.cons v (fluxTriple E i))).det = v i := by
    simpa [E,ContinuousLinearMap.det] using fluxTriple_det E i v
  have hi (i : Fin 4) := lerayChartForm_annulus_limit A hx (fluxTriple E i)
    (ψ := fun v => wirtinger φ v i / (Real.pi : ℂ)^4)
    ((wirtinger_continuous hφ i).div_const _).continuousOn
  have hh (v : V) (i : Fin 4) : (wirtinger φ v i / (Real.pi : ℂ)^4) *
      ((-6 * J * star (Matrix.of (Fin.cons v (fluxTriple E i))).det) / (G v)^4) =
      -(6 / (Real.pi : ℂ)^4) * (J * (star (v i) / (G v)^4 * wirtinger φ v i)) := by
    rw [hd]
    ring
  have hsum := tendsto_finsetSum Finset.univ (fun i _ => hi i)
  have hm := frozen_standard_annulus A hx hφ hs hcut
  rw [← hm, Finset.mul_sum]
  convert hsum using 2
  apply Finset.sum_congr rfl
  intro i _
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact .of_forall fun v => (hh v i).symm

/-- Multiplying by a moving differentiable test recovers its value at
the pole in the original chart, with the scalar normalization π⁻⁴. -/
theorem standard_test_flux (A : ProjectiveChart) {x : V} (hx : x ∈ A.target)
    {f : V → ℂ} (hf : Differentiable ℝ f) :
    let E := ContinuousLinearEquiv.refl ℂ V
    let d := (1 : ℂ) / (Real.pi : ℂ)^4
    Tendsto (fun t : ℂ => ∑ i, ∫ v in unitAnnulus, f (x+t • v) *
      ((d * wirtinger fluxCutoff v i) * (((‖t‖ : ℂ)^8 / star t) *
        lerayChartForm A A x (x+t • v) (fluxTriple E i)))) (𝓝[≠] 0) (𝓝 (f x)) := by
  let E := ContinuousLinearEquiv.refl ℂ V
  let d := (1 : ℂ) / (Real.pi : ℂ)^4
  let ψ (i : Fin 4) (v : V) := d * wirtinger fluxCutoff v i
  have hC (i : Fin 4) : ContinuousOn (ψ i) unitAnnulus :=
    (continuous_const.mul (wirtinger_continuous (fluxCutoff_contDiff 1) i)).continuousOn
  have hi (i : Fin 4) := lerayChartForm_annulus_limit A hx (fluxTriple E i) (hC i)
  have hm (i : Fin 4) := lerayChartForm_moving_test A hx (fluxTriple E i) (hC i) hf (hi i)
  have hcut : ∀ v ∉ unitAnnulus, ∀ i, wirtinger fluxCutoff v i = 0 :=
    fluxCutoff_wirtinger_off E
  have h₁ : fluxCutoff 0 = 1 := fluxCutoff_one (Metric.mem_closedBall_self (by norm_num))
  have hbase := standard_cutoff_flux A hx (fluxCutoff_contDiff 1) fluxCutoff_compact hcut
  have hbase' : Tendsto (fun t : ℂ => ∑ i, ∫ v in unitAnnulus,
      ψ i v * (((‖t‖ : ℂ)^8 / star t) * lerayChartForm A A x (x+t • v) (fluxTriple E i)))
      (𝓝[≠] 0) (𝓝 (1 : ℂ)) := by
    simpa only [ψ, d, E, div_eq_mul_inv, one_mul, h₁, mul_comm ((Real.pi : ℂ)^4)⁻¹] using hbase
  have hsum := tendsto_nhds_unique (tendsto_finsetSum Finset.univ fun i _ => hi i) hbase'
  simpa only [← Finset.mul_sum, hsum, mul_one] using tendsto_finsetSum Finset.univ fun i _ => hm i

end
end OMA.FermatFourfold.Pham.KoppelmanOff
