import HRSBoundedDisc
import OAI.NumberTheory.Transcendence.Geo.Analytic.SCV

/-! Hartogs extension for a punctured neighborhood in finite complex
dimension at least two, allowing Banach-valued functions. No bound
on the function near the missing point is assumed. -/

noncomputable section
namespace OMA.HodgeStein
open Filter Metric Set
open scoped Topology
open OAI.NumberTheory.Transcendence.Analytic (analyticAt_of_lines)

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] {f : E → F}

theorem analytic_of_continuous_off
    (hc : ContinuousAt f 0) (hf : ∀ᶠ x in 𝓝[≠] (0 : E), DifferentiableAt ℂ f x) :
    AnalyticAt ℂ f 0 := by
  apply analyticAt_of_lines
  filter_upwards [eventually_nhdsWithin_iff.mp hf] with x hx
  by_cases h : x = 0
  · subst x
    refine ⟨hc,fun v => ?_⟩
    change DifferentiableAt ℂ (fun z : ℂ => f ((0 : E) + z • v)) 0
    simp only [zero_add]
    by_cases hv : v = 0
    · simp [hv]
    let a := fun z : ℂ => z • v
    have dt (z) : DifferentiableAt ℂ a z := by unfold a; fun_prop
    have ht : Tendsto a (𝓝[≠] 0) (𝓝[≠] 0) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨?_,?_⟩
      · apply Tendsto.mono_left _ nhdsWithin_le_nhds
        simpa [a] using (dt 0).continuousAt.tendsto
      · filter_upwards [self_mem_nhdsWithin] with z hz using smul_ne_zero hz hv
    have dd : ∀ᶠ z in 𝓝[≠] (0 : ℂ), DifferentiableAt ℂ (f ∘ a) z :=
      (ht.eventually hf).mono fun z hz => hz.comp z (dt z)
    have ca : ContinuousAt (f ∘ a) 0 :=
      (show ContinuousAt f (a 0) by simpa [a] using hc).comp (dt 0).continuousAt
    exact (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
      dd ca).differentiableAt
  · exact ⟨(hx h).continuousAt,fun _ => (hx h).lineDifferentiableAt⟩

theorem hartogs_point (dim : 1 < Module.finrank ℂ E)
    (hf : ∀ᶠ x in 𝓝[≠] (0 : E), DifferentiableAt ℂ f x) :
    ∃ g : E → F, AnalyticAt ℂ g 0 ∧ g =ᶠ[𝓝[≠] (0 : E)] f := by
  let b := Module.finBasis ℂ E
  let i : Fin (Module.finrank ℂ E) := ⟨0,by omega⟩
  let j : Fin (Module.finrank ℂ E) := ⟨1,dim⟩
  let d := b i
  have hd : 0 < ‖d‖ := norm_pos_iff.mpr (b.ne_zero _)
  have hj : j ≠ i := by simp [i,j]
  have h0 : b.coord j d = 0 := by simp [d,Module.Basis.coord_apply,hj]
  have h1 : b.coord j (b j) = 1 := by simp [Module.Basis.coord_apply]
  obtain ⟨R,hr,hR⟩ := Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp hf)
  let r := R / 2 / ‖d‖
  have rp : 0 < r := by unfold r; positivity
  have rd : |r| * ‖d‖ = R / 2 := by rw [abs_of_pos rp]; exact div_mul_cancel₀ _ hd.ne'
  let U := ball (0 : E) (R / 2)
  have h (x) (hx : x ∈ U) (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) |r|)
      (hn : x + z • d ≠ 0) : DifferentiableAt ℂ f (x + z • d) := by
    refine hR (show x + z • d ∈ ball (0 : E) R from ?_) hn
    rw [mem_ball_zero_iff]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_smul]
    have le := (mul_le_mul_of_nonneg_right (mem_closedBall_zero_iff.mp hz) hd.le).trans_eq rd
    have lt := mem_ball_zero_iff.mp hx
    linarith
  have cg : ContinuousOn (discAverage f d r) U := by
    apply continuous_discAverage
    intro x hx θ
    apply DifferentiableAt.continuousAt (𝕜 := ℂ)
    refine h x hx _ (by simp) ?_
    intro e
    have he := congrArg norm (eq_neg_of_add_eq_zero_left e)
    rw [norm_neg,norm_smul,norm_circleMap_zero,rd] at he
    exact (mem_ball_zero_iff.mp hx).ne he
  have eq := discAverage_off (b.coord j) h0 h1 isOpen_ball h cg
  have near : U ∈ 𝓝 (0 : E) := ball_mem_nhds _ (half_pos hr)
  refine ⟨discAverage f d r,analytic_of_continuous_off (cg.continuousAt near) ?_,?_⟩
  · filter_upwards [mem_nhdsWithin_of_mem_nhds near,self_mem_nhdsWithin,hf] with x hx hn dx
    apply dx.congr_of_eventuallyEq
    filter_upwards [isOpen_ball.mem_nhds hx,isOpen_ne.mem_nhds hn] with y hy hy'
    exact eq y hy hy'
  · filter_upwards [mem_nhdsWithin_of_mem_nhds near,self_mem_nhdsWithin] with x hx hn
    exact eq x hx hn

end OMA.HodgeStein
