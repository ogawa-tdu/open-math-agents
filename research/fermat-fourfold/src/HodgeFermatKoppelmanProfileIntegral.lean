import HodgeFermatKoppelmanSingularityBound
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Differentiation of a translated order-seven singularity in eight real
dimensions. All directional parameters stay in one compact unit sphere. -/
namespace OMA.FermatFourfold.Pham.KoppelmanOff
open ResidueCharts Martinelli MeasureTheory Filter Set Metric
open scoped Topology
noncomputable section
set_option maxRecDepth 4096

private theorem ae_compact_eval {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology F]
    {μ : Measure V} {k : V → E} {K : Set E} (hk : Measurable k)
    (hK : IsCompact K) (hmem : ∀ᵐ h ∂μ, k h ∈ K)
    {g : E → F} (hg : ContinuousOn g K) : AEStronglyMeasurable (fun h => g (k h)) μ := by
  classical
  let : MeasurableSpace F := borel F
  let : BorelSpace F := ⟨rfl⟩
  have hm := hg.measurable_piecewise (continuous_const (y := (0 : F))).continuousOn hK.measurableSet
  exact (hm.comp hk).aestronglyMeasurable.congr (hmem.mono fun h hh => if_pos hh)

private theorem profile_integral_on {x : V} {s : ℝ} (hs : 0 < s)
    {K : Set (V × V)} (hK : IsCompact K) {k : V → V × V} (hk : Measurable k)
    {μ : Measure V} (hmem : ∀ᵐ h ∂μ, k h ∈ K) {w : V → ℝ} (hw : Integrable w μ)
    (Q : V × (V × V) → ℂ)
    (hQ : ∀ p ∈ closedBall x s ×ˢ K, ContDiffAt ℝ 1 Q p) :
    ContDiffAt ℝ 1 (fun y => ∫ h, w h • Q (y,k h) ∂μ) x := by
  let S := closedBall x s ×ˢ K
  let D (p : V × (V × V)) := fderiv ℝ (fun y => Q (y,p.2)) p.1
  have hD : ContinuousOn D S := by
    intro p hp
    let f (q : V × (V × V)) (y : V) := Q (y,q.2)
    have h : ContDiffAt ℝ 1 (Function.uncurry f) (p,p.1) :=
      (hQ p hp).comp _ (contDiffAt_snd.prodMk (contDiffAt_snd.comp _ contDiffAt_fst))
    exact (h.fderiv (g := Prod.fst) (m := 0) contDiffAt_fst (by decide)).continuousAt.continuousWithinAt
  have hC : ContinuousOn Q S := fun p hp => (hQ p hp).continuousAt.continuousWithinAt
  have hcompact : IsCompact S := (isCompact_closedBall x s).prod hK
  obtain ⟨M,hM⟩ := hcompact.exists_bound_of_continuousOn hC
  obtain ⟨N,hN⟩ := hcompact.exists_bound_of_continuousOn hD
  let F (y h : V) := w h • Q (y,k h)
  let J (y h : V) := w h • D (y,k h)
  have hmm (y : V) (hy : y ∈ closedBall x s) : AEStronglyMeasurable (F y) μ :=
    hw.aestronglyMeasurable.smul (ae_compact_eval hk hK hmem
      (hC.comp (continuousOn_const.prodMk continuousOn_id) (fun a ha => ⟨hy,ha⟩)))
  have hjm (y : V) (hy : y ∈ closedBall x s) : AEStronglyMeasurable (J y) μ :=
    hw.aestronglyMeasurable.smul (ae_compact_eval hk hK hmem
      (hD.comp (continuousOn_const.prodMk continuousOn_id) (fun a ha => ⟨hy,ha⟩)))
  have hjb (h : V) (hm : k h ∈ K) (y : V) (hy : y ∈ ball x s) :
      ‖J y h‖ ≤ ‖w h‖ * N := by
    change ‖w h • D (y,k h)‖ ≤ _
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hN (y,k h) ⟨ball_subset_closedBall hy,hm⟩) (norm_nonneg _)
  have hder (h : V) (hm : k h ∈ K) (y : V) (hy : y ∈ ball x s) :
      HasFDerivAt (fun z => F z h) (J y h) y := by
    have h' := (hQ (y,k h) ⟨ball_subset_closedBall hy,hm⟩).differentiableAt one_ne_zero
    exact (h'.comp y (hasFDerivAt_prodMk_left (𝕜 := ℝ) y (k h)).differentiableAt).hasFDerivAt.const_smul (w h)
  refine contDiffAt_one_iff.mpr ⟨fun y => ∫ h, J y h ∂μ, ball x s, ball_mem_nhds _ hs, ?_, ?_⟩
  · apply continuousOn_of_dominated (bound := fun h => ‖w h‖ * N)
      (fun y hy => hjm y (ball_subset_closedBall hy))
      (fun y hy => hmem.mono fun h hm => hjb h hm y hy) (hw.norm.mul_const N)
    filter_upwards [hmem] with h hm
    exact (continuousOn_const (c := w h)).smul (hD.comp (continuousOn_id.prodMk continuousOn_const)
      (fun y hy => ⟨ball_subset_closedBall hy,hm⟩))
  · intro y hy
    have hball := isOpen_ball.mem_nhds hy
    apply hasFDerivAt_integral_of_dominated_of_fderiv_le (F := F) (F' := J)
        (bound := fun h => ‖w h‖ * N) hball
    · filter_upwards [hball] with z hz using hmm z (ball_subset_closedBall hz)
    · apply (hw.norm.mul_const M).mono' (hmm y (ball_subset_closedBall hy))
      filter_upwards [hmem] with h hm
      change ‖w h • Q (y,k h)‖ ≤ _
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hM (y,k h) ⟨ball_subset_closedBall hy,hm⟩) (norm_nonneg _)
    · exact hjm y (ball_subset_closedBall hy)
    · exact hmem.mono hjb
    · exact hw.norm.mul_const N
    · exact hmem.mono hder

/-- A smooth directional profile times the integrable radial singularity
has a C¹ integral in the moving target. -/
theorem profileIntegral_C1 {x : V} (P : V × (V × V) → ℂ)
    (hP : ∀ u ∈ sphere (0:V) 1, ContDiffAt ℝ 1 P (x,x,u)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ r : ℝ, 0 < r → r ≤ ε →
      ContDiffAt ℝ 1 (fun y => ∫ h in ball (0:V) r,
        (‖h‖^7)⁻¹ • P (y,y+h,‖h‖⁻¹ • h)) x := by
  let G (p : (V × V) × V) := P (p.1.1,p.1.1 + p.1.2,p.2)
  let U := {p | ContDiffAt ℝ 1 G p}
  have hU : IsOpen U := isOpen_iff_mem_nhds.mpr fun p hp => ContDiffAt.eventually hp (by decide)
  have hinc : {(x,(0:V))} ×ˢ sphere (0:V) 1 ⊆ U := by
    rintro ⟨p,u⟩ ⟨hy,hu⟩
    obtain rfl : p = (x,0) := hy
    let t (p : (V × V) × V) := (p.1.1,p.1.1+p.1.2,p.2)
    have ht : ContDiffAt ℝ 1 t ((x,0),u) := by unfold t; fun_prop
    have h : ContDiffAt ℝ 1 P (t ((x,0),u)) := by simpa [t] using hP u hu
    exact h.comp (f := t) _ ht
  obtain ⟨O,W,hO,_,hx,hu,hprod⟩ := generalized_tube_lemma isCompact_singleton (isCompact_sphere (0:V) 1) hU hinc
  obtain ⟨d,hd,hsub⟩ := Metric.mem_nhds_iff.mp (hO.mem_nhds (hx (mem_singleton (x,(0:V)))))
  refine ⟨d/2,half_pos hd,?_⟩
  intro r _ hr
  let k (h : V) := (h,‖h‖⁻¹ • h)
  let K := closedBall (0:V) r ×ˢ sphere (0:V) 1
  have hkm : Measurable k := by unfold k; fun_prop
  have hmem : ∀ᵐ h ∂volume.restrict (ball (0:V) r), k h ∈ K := by
    filter_upwards [ae_restrict_mem measurableSet_ball,ae_restrict_of_ae (μ := volume) (volume.ae_ne (0:V))] with h hh hn
    refine ⟨ball_subset_closedBall hh,?_⟩
    simp [k,norm_smul,hn]
  have hw : IntegrableOn (fun h : V => (‖h‖^7)⁻¹) (ball 0 r) := by
    apply integrableOn_ball_of_norm_le_rpow (C := 1) (α := 7)
      (by rw [real_dimension]; decide) (by rw [real_dimension]; norm_num)
    · exact .of_forall fun h => by simp [Real.rpow_neg (norm_nonneg _),Real.rpow_ofNat]
    · exact (show Measurable (fun h : V => (‖h‖^7)⁻¹) by fun_prop).aestronglyMeasurable
  apply profile_integral_on (s := d/2) (half_pos hd) ((isCompact_closedBall _ _).prod (isCompact_sphere _ _)) hkm hmem hw
    (fun p => G ((p.1,p.2.1),p.2.2))
  intro p hp
  have hdist : (p.1,p.2.1) ∈ ball (x,(0:V)) d := by
    rw [mem_ball,Prod.dist_eq,max_lt_iff]
    exact ⟨lt_of_le_of_lt hp.1 (half_lt_self hd),lt_of_le_of_lt hp.2.1 (lt_of_le_of_lt hr (half_lt_self hd))⟩
  exact (show ContDiffAt ℝ 1 G ((p.1,p.2.1),p.2.2) from hprod ⟨hsub hdist,hu hp.2.2⟩).comp
    (f := fun q : V × (V × V) => ((q.1,q.2.1),q.2.2)) p
    ((contDiffAt_fst.prodMk (contDiffAt_fst.comp _ contDiffAt_snd)).prodMk (contDiffAt_snd.comp _ contDiffAt_snd))

end
end OMA.FermatFourfold.Pham.KoppelmanOff
