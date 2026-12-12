import HodgeFermatKoppelmanSingularityBound
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Differentiation of a translated order-seven singularity in eight real
dimensions. All directional parameters stay in one compact unit sphere. -/
namespace OMA.FermatFourfold.Pham.KoppelmanOff
open ResidueCharts Martinelli MeasureTheory Filter Set Metric
open scoped Topology ContDiff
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

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [MeasurableSpace D] [BorelSpace D]

/-- Integration against a fixed integrable weight preserves each finite order of
regularity of a parameter on a compact set. The observable `k` only needs to
be measurable and to lie almost everywhere in that set. -/
theorem compactProfileIntegral_CN (n : ℕ) {x : V} {s : ℝ} (hs : 0 < s)
    {K : Set D} (hK : IsCompact K) {k : V → D} (hk : Measurable k)
    {μ : Measure V} (hmem : ∀ᵐ h ∂μ, k h ∈ K) {w : V → ℝ} (hw : Integrable w μ)
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (Q : V × D → F) (hQ : ∀ p ∈ closedBall x s ×ˢ K, ContDiffAt ℝ n Q p) :
    ContDiffAt ℝ n (fun y => ∫ h, w h • Q (y,k h) ∂μ) x := by
  let S := closedBall x s ×ˢ K
  have hcompact : IsCompact S := (isCompact_closedBall x s).prod hK
  induction n generalizing F with
  | zero =>
    have hc : ContinuousOn Q S := fun p hp => (hQ p hp).continuousAt.continuousWithinAt
    obtain ⟨M,hM⟩ := hcompact.exists_bound_of_continuousOn hc
    refine contDiffAt_zero.mpr ⟨closedBall x s, closedBall_mem_nhds _ hs, ?_⟩
    apply continuousOn_of_dominated (bound := fun h => ‖w h‖ * M)
    · intro y hy
      exact hw.aestronglyMeasurable.smul (ae_compact_eval hk hK hmem
        (hc.comp (continuousOn_const.prodMk continuousOn_id) (fun a ha => ⟨hy,ha⟩)))
    · intro y hy
      filter_upwards [hmem] with h hh
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hM (y,k h) ⟨hy,hh⟩) (norm_nonneg _)
    · exact hw.norm.mul_const M
    · filter_upwards [hmem] with h hh
      exact (continuousOn_const (c := w h)).smul (hc.comp (continuousOn_id.prodMk continuousOn_const)
        (fun y hy => ⟨hy,hh⟩))
  | succ n ih =>
    let R (p : V × D) := fderiv ℝ (fun y => Q (y,p.2)) p.1
    have hR (p : V × D) (hp : p ∈ S) : ContDiffAt ℝ n R p := by
      let f (q : V × D) (y : V) := Q (y,q.2)
      have h : ContDiffAt ℝ (n+1 : ℕ) (Function.uncurry f) (p,p.1) :=
        (hQ p hp).comp _ (contDiffAt_snd.prodMk (contDiffAt_snd.comp _ contDiffAt_fst))
      exact h.fderiv (g := Prod.fst) (m := n) contDiffAt_fst (by simp)
    have hc : ContinuousOn Q S := fun p hp => (hQ p hp).continuousAt.continuousWithinAt
    have hd : ContinuousOn R S := fun p hp => (hR p hp).continuousAt.continuousWithinAt
    obtain ⟨M,hM⟩ := hcompact.exists_bound_of_continuousOn hc
    obtain ⟨N,hN⟩ := hcompact.exists_bound_of_continuousOn hd
    let F₀ (y h : V) := w h • Q (y,k h)
    let J (y h : V) := w h • R (y,k h)
    have hmm (y : V) (hy : y ∈ closedBall x s) : AEStronglyMeasurable (F₀ y) μ :=
      hw.aestronglyMeasurable.smul (ae_compact_eval hk hK hmem
        (hc.comp (continuousOn_const.prodMk continuousOn_id) (fun a ha => ⟨hy,ha⟩)))
    refine contDiffAt_succ_iff_hasFDerivAt.mpr ⟨fun y => ∫ h, J y h ∂μ, ?_, ih R hR⟩
    refine ⟨ball x s,ball_mem_nhds _ hs,?_⟩
    intro y hy
    have hball := isOpen_ball.mem_nhds hy
    apply hasFDerivAt_integral_of_dominated_of_fderiv_le (F := F₀) (F' := J)
        (bound := fun h => ‖w h‖ * N) hball
    · filter_upwards [hball] with z hz using hmm z (ball_subset_closedBall hz)
    · apply (hw.norm.mul_const M).mono' (hmm y (ball_subset_closedBall hy))
      filter_upwards [hmem] with h hh
      change ‖w h • Q (y,k h)‖ ≤ _
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hM (y,k h) ⟨ball_subset_closedBall hy,hh⟩) (norm_nonneg _)
    · exact hw.aestronglyMeasurable.smul (ae_compact_eval hk hK hmem
        (hd.comp (continuousOn_const.prodMk continuousOn_id) (fun a ha => ⟨ball_subset_closedBall hy,ha⟩)))
    · filter_upwards [hmem] with h hh
      intro z hz
      change ‖w h • R (z,k h)‖ ≤ _
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hN (z,k h) ⟨ball_subset_closedBall hz,hh⟩) (norm_nonneg _)
    · exact hw.norm.mul_const N
    · filter_upwards [hmem] with h hh
      intro z hz
      have h' := (hQ (z,k h) ⟨ball_subset_closedBall hz,hh⟩).differentiableAt (by simp)
      exact (h'.comp z (hasFDerivAt_prodMk_left (𝕜 := ℝ) z (k h)).differentiableAt).hasFDerivAt.const_smul (w h)

/-- Smoothness throughout a fixed compact parameter region gives a smooth integral. -/
theorem compactProfileIntegral_smooth {x : V} {s : ℝ} (hs : 0 < s)
    {K : Set D} (hK : IsCompact K) {k : V → D} (hk : Measurable k)
    {μ : Measure V} (hmem : ∀ᵐ h ∂μ, k h ∈ K) {w : V → ℝ} (hw : Integrable w μ)
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (Q : V × D → F) (hQ : ∀ p ∈ closedBall x s ×ˢ K, ContDiffAt ℝ ∞ Q p) :
    ContDiffAt ℝ ∞ (fun y => ∫ h, w h • Q (y,k h) ∂μ) x :=
  contDiffAt_infty.mpr fun n => compactProfileIntegral_CN n hs hK hk hmem hw Q
    (fun p hp => contDiffAt_infty.mp (hQ p hp) n)

/-- A smooth directional profile times the integrable radial singularity
has a parameter integral of the same finite differentiability order. -/
theorem profileIntegral_CN (n : ℕ) {x : V} (P : V × (V × V) → ℂ)
    (hP : ∀ u ∈ sphere (0:V) 1, ContDiffAt ℝ n P (x,x,u)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ r : ℝ, 0 < r → r ≤ ε →
      ContDiffAt ℝ n (fun y => ∫ h in ball (0:V) r,
        (‖h‖^7)⁻¹ • P (y,y+h,‖h‖⁻¹ • h)) x := by
  let G (p : (V × V) × V) := P (p.1.1,p.1.1 + p.1.2,p.2)
  let U := {p | ContDiffAt ℝ n G p}
  have hU : IsOpen U := isOpen_iff_mem_nhds.mpr fun p hp => ContDiffAt.eventually hp (by simp)
  have hinc : {(x,(0:V))} ×ˢ sphere (0:V) 1 ⊆ U := by
    rintro ⟨p,u⟩ ⟨hy,hu⟩
    obtain rfl : p = (x,0) := hy
    let t (p : (V × V) × V) := (p.1.1,p.1.1+p.1.2,p.2)
    have ht : ContDiffAt ℝ n t ((x,0),u) := by unfold t; fun_prop
    have h : ContDiffAt ℝ n P (t ((x,0),u)) := by simpa [t] using hP u hu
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
  apply compactProfileIntegral_CN n (s := d/2) (half_pos hd) ((isCompact_closedBall _ _).prod (isCompact_sphere _ _)) hkm hmem hw
    (fun p => G ((p.1,p.2.1),p.2.2))
  intro p hp
  have hdist : (p.1,p.2.1) ∈ ball (x,(0:V)) d := by
    rw [mem_ball,Prod.dist_eq,max_lt_iff]
    exact ⟨lt_of_le_of_lt hp.1 (half_lt_self hd),lt_of_le_of_lt hp.2.1 (lt_of_le_of_lt hr (half_lt_self hd))⟩
  exact (show ContDiffAt ℝ n G ((p.1,p.2.1),p.2.2) from hprod ⟨hsub hdist,hu hp.2.2⟩).comp
    (f := fun q : V × (V × V) => ((q.1,q.2.1),q.2.2)) p
    ((contDiffAt_fst.prodMk (contDiffAt_fst.comp _ contDiffAt_snd)).prodMk (contDiffAt_snd.comp _ contDiffAt_snd))

end
end OMA.FermatFourfold.Pham.KoppelmanOff
