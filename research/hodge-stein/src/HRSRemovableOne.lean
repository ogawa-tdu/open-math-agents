import HRSBoundedDisc

/-! Bounded holomorphic functions extend over a countable closed
exceptional set in one complex variable. Baire's theorem makes every
nonempty locally closed countable exceptional locus have an isolated
point, to which the classical removable singularity theorem applies. -/
noncomputable section
namespace OMA.HodgeStein
open Filter Metric Set
open scoped Topology

theorem countable_isolated {s : Set ℂ} (c : s.Countable) (l : IsLocallyClosed s)
    (ne : s.Nonempty) : ∃ x ∈ s, ∀ᶠ y in 𝓝 x, y ∈ s → y = x := by
  let : LocallyCompactSpace s := l.locallyCompactSpace
  let : Nonempty s := ne.to_subtype
  let : Countable s := c.to_subtype
  obtain ⟨x,y,hy⟩ := nonempty_interior_of_iUnion_of_closed (f := fun i : s => {i})
    (fun _ => isClosed_singleton) (by ext; simp)
  have e : y = x := (show y ∈ ({x} : Set s) from interior_subset hy)
  subst x
  refine ⟨_,y.property,eventually_nhdsWithin_iff.mp ?_⟩
  apply (eventually_nhds_subtype_iff s y (fun t => t = y.val)).mp
  filter_upwards [mem_interior_iff_mem_nhds.mp hy] with z hz
  exact congrArg Subtype.val (show z = y from hz)

theorem removable_countable {U G : Set ℂ} {f : ℂ → ℂ} {M : ℝ}
    (ou : IsOpen U) (og : IsOpen G) (cnt : Gᶜ.Countable)
    (hf : ∀ z ∈ U ∩ G, AnalyticAt ℂ f z) (hb : ∀ z ∈ U ∩ G, ‖f z‖ ≤ M) :
    ∃ g : ℂ → ℂ, (∀ z ∈ U, AnalyticAt ℂ g z) ∧ EqOn g f (U ∩ G) := by
  have dg : Dense G := by simpa using cnt.dense_compl ℂ
  have nb (x : ℂ) : (𝓝[G] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (dg x)
  let g : ℂ → ℂ := fun x => limUnder (𝓝[G] x) f
  have eq : EqOn g f (U ∩ G) := by
    intro x hx
    let := nb x
    exact ((hf x hx).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).limUnder_eq
  refine ⟨g,?_,eq⟩
  let s := U \ {x | AnalyticAt ℂ g x}
  have sub : s ⊆ Gᶜ := by
    intro z hz hz'
    apply hz.2
    apply (hf z ⟨hz.1,hz'⟩).congr
    filter_upwards [(ou.inter og).mem_nhds ⟨hz.1,hz'⟩] with w hw using (eq hw).symm
  have ls : IsLocallyClosed s := ou.isLocallyClosed.inter
    (isOpen_analyticAt ℂ g).isClosed_compl.isLocallyClosed
  intro z hz
  by_contra h
  obtain ⟨x,hx,iso⟩ := countable_isolated (cnt.mono sub) ls ⟨z,hz,h⟩
  let v := {y | y ∈ U ∧ (y ∈ s → y = x)}
  have vn : v ∈ 𝓝 x := inter_mem (ou.mem_nhds hx.1) iso
  have ag (w) (hw : w ∈ v \ {x}) : AnalyticAt ℂ g w := by
    by_contra no
    exact hw.2 (hw.1.2 ⟨hw.1.1,no⟩)
  have diff : DifferentiableOn ℂ g (v \ {x}) :=
    fun w hw => (ag w hw).differentiableAt.differentiableWithinAt
  have bound : BddAbove (norm ∘ g '' (v \ {x})) := by
    refine ⟨M,?_⟩
    rintro _ ⟨w,hw,rfl⟩
    let := nb w
    apply le_of_tendsto ((ag w hw).continuousAt.tendsto.norm.mono_left
      (nhdsWithin_le_nhds (s := G)))
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (ou.mem_nhds hw.1.1)] with t ht hu
    change ‖g t‖ ≤ M
    rw [eq ⟨hu,ht⟩]
    exact hb t ⟨hu,ht⟩
  let q := Function.update g x (limUnder (𝓝[≠] x) g)
  have aq : AnalyticAt ℂ q x :=
    (Complex.differentiableOn_update_limUnder_of_bddAbove vn diff bound).analyticAt vn
  have ex : g x = q x := by
    let := nb x
    apply Tendsto.limUnder_eq
    apply (aq.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (ou.mem_nhds hx.1)] with t ht hu
    have tx : t ≠ x := fun e => sub hx (e ▸ ht)
    simp [q,tx,eq ⟨hu,ht⟩]
  apply hx.2
  apply aq.congr
  filter_upwards with y
  by_cases hy : y = x
  · simpa [hy] using ex.symm
  · simp [q,hy]

end OMA.HodgeStein
