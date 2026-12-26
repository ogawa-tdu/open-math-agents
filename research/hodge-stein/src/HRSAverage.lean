import HRSBoundedDisc

/-! Holomorphic dependence of the circular average on its center. -/
noncomputable section
namespace OMA.HodgeStein
open MeasureTheory Filter Set Metric
open scoped Topology

theorem diff_discAverage {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {f : E → ℂ} {x d : E} {r : ℝ}
    (h : ∀ θ : ℝ, AnalyticAt ℂ f (x + circleMap 0 r θ • d)) :
    DifferentiableAt ℂ (discAverage f d r) x := by
  let b := 2 * Real.pi
  have hb : 0 ≤ b := by unfold b; positivity
  let K := Icc 0 b
  let p (q : E × ℝ) := q.1 + circleMap 0 r q.2 • d
  have cp : Continuous p := continuous_fst.add
    (((continuous_circleMap 0 r).comp continuous_snd).smul continuous_const)
  have op : IsOpen {z | AnalyticAt ℂ f z} :=
    isOpen_iff_mem_nhds.mpr fun _ hz => AnalyticAt.eventually_analyticAt hz
  have sub : ({x} : Set E) ×ˢ K ⊆ p ⁻¹' {z | AnalyticAt ℂ f z} := by
    rintro ⟨y,θ⟩ ⟨hy,_⟩
    change y = x at hy
    subst y
    exact h θ
  obtain ⟨U,V,oU,_,mx,mK,sub'⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc (op.preimage cp) sub
  obtain ⟨ε,pos,inside⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (oU.mem_nhds (mx rfl))
  let S := closedBall x ε
  have hx : x ∈ S := mem_closedBall_self pos.le
  have ha {y : E} {θ : ℝ} (hy : y ∈ S) (ht : θ ∈ K) : AnalyticAt ℂ f (p (y,θ)) :=
    sub' ⟨inside hy,mK ht⟩
  let F (y : E) (θ : ℝ) := f (p (y,θ))
  let D (y : E) (θ : ℝ) := fderiv ℂ f (p (y,θ))
  have hd : ContinuousOn (Function.uncurry D) (S ×ˢ K) :=
    fun q hq => ((ha hq.1 hq.2).fderiv.continuousAt.comp cp.continuousAt).continuousWithinAt
  have hk : IsCompact (S ×ˢ K) := (isCompact_closedBall _ _).prod isCompact_Icc
  obtain ⟨M,hM⟩ := hk.exists_bound_of_continuousOn hd
  have int (y) (hy : y ∈ S) : IntegrableOn (F y) (Ioc 0 b) := by
    have ct : Continuous (fun θ => p (y,θ)) := cp.comp (continuous_const.prodMk continuous_id)
    have cf : ContinuousOn (F y) K := fun θ ht =>
      ((ha hy ht).continuousAt.comp (f := fun θ => p (y,θ)) ct.continuousAt).continuousWithinAt
    exact (cf.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have cd : ContinuousOn (D x) K := hd.comp (continuous_const.prodMk continuous_id).continuousOn
    (fun _ ht => ⟨hx,ht⟩)
  have hi : HasFDerivAt (fun y => ∫ θ in Ioc 0 b, F y θ) (∫ θ in Ioc 0 b, D x θ) x := by
    apply hasFDerivAt_integral_of_dominated_of_fderiv_le (F := F) (F' := D)
      (bound := fun _ => M) (closedBall_mem_nhds x pos)
    · filter_upwards [closedBall_mem_nhds x pos] with y hy using (int y hy).aestronglyMeasurable
    · exact int x hx
    · exact ((cd.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ ht
      exact fun y hy => hM (y,θ) ⟨hy,Ioc_subset_Icc_self ht⟩
    · exact (continuous_const.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ ht
      intro y hy
      exact (ha hy (Ioc_subset_Icc_self ht)).differentiableAt.hasFDerivAt.comp y
        ((hasFDerivAt_id (𝕜 := ℂ) y).add_const (circleMap 0 r θ • d))
  unfold discAverage Real.circleAverage
  simp only [intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 2 * Real.pi from hb)]
  exact hi.differentiableAt.const_smul b⁻¹

end OMA.HodgeStein
