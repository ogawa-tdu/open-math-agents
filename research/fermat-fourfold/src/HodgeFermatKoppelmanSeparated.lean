import HodgeFermatKoppelmanOffRegular
import HodgeFermatKoppelmanOffIntegral

namespace OMA.FermatFourfold.Pham.KoppelmanOff
open ResidueCharts Martinelli
noncomputable section
open MeasureTheory Set
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

local instance : TopologicalSpace (V →L[ℝ] TargetThree) :=
  (inferInstance : SeminormedAddGroup (V →L[ℝ] TargetThree)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

private theorem continuousWeighted {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : V × V → ℂ} {D : V × V → E} {S : Set (V × V)}
    (hf : ContinuousOn f S) (hD : ContinuousOn D S) : ContinuousOn (fun p => f p • D p) S :=
  hf.smul hD

/-- A continuous coefficient in the source suffices. Joint first-order
regularity of the unweighted kernel gives the compact derivative bound. -/
private theorem integrate_closed (μ : Measure V) [IsLocallyFiniteMeasure μ]
    {L : V × V → TargetThree} {g : V → ℂ} {K U : Set V}
    (hK : IsCompact K) (hU : IsOpen U) (hg : ContinuousOn g K)
    (hker : ∀ p ∈ K ×ˢ U, ContDiffAt ℝ 1 L p)
    (hzero : ∀ a ∈ K, ∀ y ∈ U, ∀ v, dbarThree (fun z => L (a,z)) y v = 0)
    {y : V} (hy : y ∈ U) (v : Fin 4 → V) :
    dbarThree (fun z => ∫ a in K, g a • L (a,z) ∂μ) y v = 0 := by
  have hd (a z : V) (ha : a ∈ K) (hz : z ∈ U) :
      DifferentiableAt ℝ (fun t => L (a,t)) z :=
    ((hker (a,z) ⟨ha,hz⟩).differentiableAt one_ne_zero).comp z
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) a z).differentiableAt
  have hF (z : V) (hz : z ∈ U) : ContinuousOn (fun a => L (a,z)) K := by
    intro a ha
    let j : V → V × V := fun e => (e,z)
    have hj : ContinuousAt j a := (hasFDerivAt_prodMk_left (𝕜 := ℝ) a z).continuousAt
    have hl : ContinuousAt L (j a) := (hker (a,z) ⟨ha,hz⟩).continuousAt
    exact (hl.comp hj).continuousWithinAt
  have hpart : ContinuousOn (fun p : V × V => fderiv ℝ (fun t => L (p.1,t)) p.2) (K ×ˢ U) := by
    intro p hp
    let f (q : V × V) (z : V) := L (q.1,z)
    have hf : ContDiffAt ℝ 1 (Function.uncurry f) (p,p.2) :=
      (hker p hp).comp _ ((contDiffAt_fst.comp _ contDiffAt_fst).prodMk contDiffAt_snd)
    exact (hf.fderiv (g := Prod.snd) (m := 0) contDiffAt_snd (by decide)).continuousAt.continuousWithinAt
  have hc (z : V) (hz : z ∈ U) : ContinuousOn (fun a => g a • L (a,z)) K := hg.smul (hF z hz)
  have hdiff (a : V) (ha : a ∈ K) (z : V) (hz : z ∈ U) :
      DifferentiableAt ℝ (fun t => g a • L (a,t)) z := (hd a z ha hz).const_smul (g a)
  have hD : ContinuousOn (fun p : V × V => fderiv ℝ (fun t => g p.1 • L (p.1,t)) p.2) (K ×ˢ U) := by
    have hg' : ContinuousOn (fun p : V × V => g p.1) (K ×ˢ U) :=
      hg.comp continuousOn_fst (fun _ hp => hp.1)
    exact (continuousWeighted (E := V →L[ℝ] TargetThree) hg' hpart).congr
      fun p hp => fderiv_fun_const_smul (hd p.1 p.2 hp.1 hp.2) (g p.1)
  rw [dbarThree_compactIntegral μ hK hU hy hc hdiff hD v]
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro a ha
  rw [dbar_const_smul _ (hd a y ha hy), hzero a ha y hy, mul_zero]

theorem dbar_lerayIntegral (A B : ProjectiveChart)
    (μ : Measure V) [IsLocallyFiniteMeasure μ] {K U : Set V}
    (hK : IsCompact K) (hU : IsOpen U) (ha : K ⊆ A.target) (hz : U ⊆ B.target)
    (hne : ∀ a ∈ K, ∀ z ∈ U, A.point a ≠ B.point z)
    {g : V → ℂ} (hg : ContinuousOn g K) {y : V} (hy : y ∈ U) (v : Fin 4 → V) :
    dbarThree (fun z => ∫ a in K, g a • lerayChartForm A B a z ∂μ) y v = 0 :=
  integrate_closed (L := fun p => lerayChartForm A B p.1 p.2) μ hK hU hg
    (fun ⟨a,z⟩ h => lerayChartForm_jointSmooth A B (ha h.1) (hz h.2) (hne a h.1 z h.2))
    (fun a h z hz' => dbar_lerayChartForm A B (ha h) (hz hz') (hne a h z hz')) hy v

/-- Outside the projective image of a compact source set, the integrated
chart kernel is closed at the evaluation point. Compactness supplies the
uniformly separated neighbourhood needed for differentiation. -/
theorem dbar_lerayIntegral_outside (A B : ProjectiveChart)
    (μ : Measure V) [IsLocallyFiniteMeasure μ] {K : Set V}
    (hK : IsCompact K) (ha : K ⊆ A.target) {g : V → ℂ} (hg : ContinuousOn g K)
    {y : V} (hy : y ∈ B.target) (hout : B.point y ∉ A.point '' K) (v : Fin 4 → V) :
    dbarThree (fun z => ∫ a in K, g a • lerayChartForm A B a z ∂μ) y v = 0 := by
  have hC := hK.image_of_continuousOn ((A.point_smoothOn 1).continuousOn.mono ha)
  let U := B.target ∩ B.point ⁻¹' (A.point '' K)ᶜ
  have hU : IsOpen U := (B.point_smoothOn 1).continuousOn.isOpen_inter_preimage
    B.hol.1 hC.isClosed.isOpen_compl
  exact dbar_lerayIntegral A B μ hK hU ha Set.inter_subset_left
    (fun a h z hz he => hz.2 ⟨a,h,he⟩) hg ⟨hy,hout⟩ v

end
end OMA.FermatFourfold.Pham.KoppelmanOff
