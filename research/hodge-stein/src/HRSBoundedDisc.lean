import Mathlib

/-! Hartogs extension across one point. A fixed family of parallel
complex discs defines a continuous average near zero. On discs which
miss the puncture this recovers the original function. -/

noncomputable section
namespace OMA.HodgeStein
open Filter Metric Set
open scoped Topology

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] {f : E → F}

def discAverage (f : E → F) (d : E) (r : ℝ) (x : E) : F :=
  Real.circleAverage (fun z : ℂ => f (x + z • d)) 0 r

theorem continuous_discAverage {d : E} {r : ℝ} {U : Set E}
    (h : ∀ x ∈ U, ∀ θ : ℝ, ContinuousAt f (x + circleMap 0 r θ • d)) :
    ContinuousOn (discAverage f d r) U := by
  rw [continuousOn_iff_continuous_domRestrict]
  apply (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' _ _ _).const_smul
  let p := fun q : U × ℝ => q.1.val + circleMap 0 r q.2 • d
  have cp : Continuous p := by unfold p; fun_prop
  change Continuous (f ∘ p)
  exact continuous_iff_continuousAt.mpr fun q =>
    (show ContinuousAt f (p q) from h _ q.1.property q.2).comp (cp.continuousAt (x := q))

variable [CompleteSpace F]

theorem discAverage_value {x d : E} {r : ℝ}
    (h : ∀ z ∈ closedBall (0 : ℂ) |r|, DifferentiableAt ℂ f (x + z • d)) :
    discAverage f d r x = f x := by
  let b := fun z : ℂ => f (x + z • d)
  have hb : DifferentiableOn ℂ b (closedBall 0 |r|) := by
    intro z hz
    have ha : DifferentiableAt ℂ (fun w : ℂ => x + w • d) z := by fun_prop
    exact ((h z hz).comp z ha).differentiableWithinAt
  have h' : DiffContOnCl ℂ b (ball 0 |r|) :=
    ⟨hb.mono ball_subset_closedBall,hb.continuousOn.mono closure_ball_subset_closedBall⟩
  exact (DiffContOnCl.circleAverage (R := r) h').trans (by simp [b])

theorem discAverage_off {d u : E} (l : E →ₗ[ℂ] ℂ) (hd : l d = 0) (hu : l u = 1)
    {r : ℝ} {U : Set E} (ho : IsOpen U)
    (h : ∀ x ∈ U, ∀ z ∈ closedBall (0 : ℂ) |r|, x + z • d ≠ 0 →
      DifferentiableAt ℂ f (x + z • d))
    (hc : ContinuousOn (discAverage f d r) U) (x : E) (hx : x ∈ U) (hne : x ≠ 0) :
    discAverage f d r x = f x := by
  have good (y : E) (hy : y ∈ U) (hn : l y ≠ 0) : discAverage f d r y = f y := by
    apply discAverage_value
    intro z hz
    apply h y hy z hz
    intro e
    exact hn (by simpa [hd] using congrArg l e)
  by_cases hn : l x = 0
  · let a := fun t : ℂ => x + t • u
    have tend : Tendsto a (𝓝[≠] 0) (𝓝 x) := by
      apply Tendsto.mono_left _ nhdsWithin_le_nhds
      simpa [a] using (show Continuous a by unfold a; fun_prop).tendsto 0
    have dx : DifferentiableAt ℂ f x := by
      simpa using h x hx 0 (mem_closedBall_self (abs_nonneg _)) (by simpa using hne)
    refine tendsto_nhds_unique_of_eventuallyEq
      ((hc.continuousAt (ho.mem_nhds hx)).tendsto.comp tend)
      (dx.continuousAt.tendsto.comp tend) ?_
    filter_upwards [tend (ho.mem_nhds hx),self_mem_nhdsWithin] with t ht ht'
    exact good (a t) ht (by simpa [a,hn,hu] using (show t ≠ 0 from ht'))
  · exact good x hx hn

end OMA.HodgeStein
