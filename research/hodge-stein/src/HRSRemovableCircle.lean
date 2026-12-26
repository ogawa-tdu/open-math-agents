import HRSRemovableOne

/-! A circle avoiding the exceptional set can be chosen by excluding
a countable family of radii. Compactness gives a neighborhood where
all translates work, and the mean value property on each generic disc
applies after removing the countable singularities. -/
noncomputable section
namespace OMA.HodgeStein
open Filter Metric Set
open scoped Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {U G : Set E} {f : E → ℂ} {M : ℝ} {x d : E} {r : ℝ}

theorem disc_tube {s : Set ℂ} (cs : IsCompact s) (ou : IsOpen U)
    (h : ∀ t ∈ s, x + t • d ∈ U) : ∀ᶠ y in 𝓝 x, ∀ t ∈ s, y + t • d ∈ U := by
  let p : E × ℂ → E := fun z => z.1 + z.2 • d
  have cp : Continuous p := by unfold p; fun_prop
  obtain ⟨u,v,hu,_,hu',hv',sub⟩ := generalized_tube_lemma (isCompact_singleton (x := x))
    cs (ou.preimage cp) (by rintro ⟨y,t⟩ ⟨(rfl : y = x),ht⟩; exact h t ht)
  filter_upwards [hu.mem_nhds (hu' rfl)] with y hy
  exact fun t ht => sub (a := (y,t)) ⟨hy,hv' ht⟩

theorem good_radius (ou : IsOpen U) (og : IsOpen G) (hx : x ∈ U)
    (cnt : {t : ℂ | x + t • d ∉ G}.Countable) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ y in 𝓝 x,
      (∀ t ∈ closedBall (0 : ℂ) |r|, y + t • d ∈ U) ∧
      (∀ t ∈ sphere (0 : ℂ) |r|, y + t • d ∈ G) := by
  have c : Continuous (fun t : ℂ => x + t • d) := by fun_prop
  have h : ∀ᶠ t : ℂ in 𝓝 0, x + t • d ∈ U :=
    (c.tendsto _).eventually (ou.mem_nhds (by simpa using hx))
  obtain ⟨R,hR,sub⟩ := Metric.mem_nhds_iff.mp h
  obtain ⟨r,hr,avoid⟩ := ((cnt.image (fun t => ‖t‖)).dense_compl ℝ).inter_open_nonempty
    (Ioo 0 R) isOpen_Ioo (nonempty_Ioo.mpr hR)
  refine ⟨r,hr.1,?_⟩
  rw [abs_of_pos hr.1]
  refine (disc_tube (isCompact_closedBall _ _) ou ?_).and
    (disc_tube (isCompact_sphere _ _) og ?_)
  · intro t ht
    exact sub (closedBall_subset_ball hr.2 ht)
  · intro t ht
    by_contra nt
    exact avoid ⟨t,nt,mem_sphere_zero_iff_norm.mp ht⟩

theorem disc_countable_value (ou : IsOpen U) (og : IsOpen G)
    (hf : ∀ z ∈ U ∩ G, AnalyticAt ℂ f z) (hb : ∀ z ∈ U ∩ G, ‖f z‖ ≤ M)
    (cnt : {t : ℂ | x + t • d ∉ G}.Countable) (hx : x ∈ G)
    (inside : ∀ t ∈ closedBall (0 : ℂ) |r|, x + t • d ∈ U)
    (edge : ∀ t ∈ sphere (0 : ℂ) |r|, x + t • d ∈ G) :
    discAverage f d r x = f x := by
  let p : ℂ → E := fun t => x + t • d
  have cp : Continuous p := by unfold p; fun_prop
  have ap (t) : AnalyticAt ℂ p t := analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  obtain ⟨g,hg,eq⟩ := removable_countable (ou.preimage cp) (og.preimage cp)
    (f := f ∘ p) (M := M) cnt (fun t h => (hf (p t) h).comp (ap t)) (fun t h => hb (p t) h)
  have dg : DifferentiableOn ℂ g (closedBall (0 : ℂ) |r|) :=
    fun t ht => (hg t (inside _ ht)).differentiableAt.differentiableWithinAt
  have dc : DiffContOnCl ℂ g (ball (0 : ℂ) |r|) :=
    ⟨dg.mono ball_subset_closedBall,dg.continuousOn.mono closure_ball_subset_closedBall⟩
  change Real.circleAverage (f ∘ p) 0 r = f x
  rw [Real.circleAverage_congr_sphere (f₂ := g)
    (fun t ht => (eq ⟨inside _ (sphere_subset_closedBall ht),edge _ ht⟩).symm),dc.circleAverage]
  simpa [p] using eq (x := 0)
    ⟨inside _ (mem_closedBall_self (abs_nonneg _)),by simpa [p] using hx⟩

end OMA.HodgeStein
