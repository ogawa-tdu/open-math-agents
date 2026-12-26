import HRSRemovableCircle
import HRSAverage
import HRSExtends
import OAI.NumberTheory.Transcendence.Geo.Analytic.SCV

/-! A line criterion for bounded holomorphic extension in several complex
variables. The average is holomorphic on a neighborhood of any base point
with a good circle. On the original domain the mean value identity extends
from generic parallel lines by continuity. Local extensions glue because
the original domain is dense. -/
noncomputable section
namespace OMA.HodgeStein
open Filter Set Metric
open scoped Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {U G : Set E} {f : E → ℂ} {M : ℝ}

theorem removable_lines (ou : IsOpen U) (og : IsOpen G)
    (rad : ∀ b ∈ U, ∃ d : E, {t : ℂ | b + t • d ∉ G}.Countable)
    (par : ∀ d : E, Dense {b : E | {t : ℂ | b + t • d ∉ G}.Countable})
    (hf : ∀ z ∈ U ∩ G, AnalyticAt ℂ f z) (hb : ∀ z ∈ U ∩ G, ‖f z‖ ≤ M) :
    ∃ g : E → ℂ, (∀ z ∈ U, AnalyticAt ℂ g z) ∧ EqOn g f (U ∩ G) := by
  have dg : Dense G := by
    apply (par 0).mono
    intro y hy
    obtain ⟨t,ht⟩ := (Set.Countable.dense_compl ℂ hy).nonempty
    simpa using ht
  have nb (x : E) : (𝓝[G] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (dg x)
  let g : E → ℂ := fun x => limUnder (𝓝[G] x) f
  refine ⟨g,?_,?_⟩
  · intro x hx
    obtain ⟨d,cnt⟩ := rad x hx
    obtain ⟨r,_,tube⟩ := good_radius ou og hx cnt
    let a := discAverage f d r
    have da : ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ a y := by
      filter_upwards [tube] with y hy
      apply diff_discAverage
      intro θ
      exact hf _ ⟨hy.1 _ (by simp),hy.2 _ (by simp)⟩
    have aa : AnalyticAt ℂ a x :=
      OAI.NumberTheory.Transcendence.Analytic.analyticAt_iff.mpr da
    have same : ∀ᶠ y in 𝓝 x, y ∈ G → a y = f y := by
      filter_upwards [da,ou.mem_nhds hx,eventually_eventually_nhds.mpr tube] with y dy uy ty
      intro gy
      let W := {b : E | {t : ℂ | b + t • d ∉ G}.Countable}
      have wn : (𝓝[W] y).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (par d y)
      refine tendsto_nhds_unique_of_eventuallyEq
        (dy.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := W)))
        ((hf y ⟨uy,gy⟩).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (og.mem_nhds gy),
        mem_nhdsWithin_of_mem_nhds ty] with z hz gz tz
      exact disc_countable_value ou og hf hb hz gz tz.1 tz.2
    apply aa.congr
    filter_upwards [da,eventually_eventually_nhds.mpr same] with y dy sy
    let _ := nb y
    symm
    apply Tendsto.limUnder_eq
    apply (dy.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
    exact eventually_nhdsWithin_iff.mpr sy
  · intro y hy
    let _ := nb y
    exact ((hf y hy).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).limUnder_eq

theorem extends_of_lines {U G : Set (Fin 3 → ℂ)} (ou : IsOpen U) (og : IsOpen G)
    (rad : ∀ b, ∃ d, {t : ℂ | b + t • d ∉ G}.Countable)
    (par : ∀ d, Dense {b | {t : ℂ | b + t • d ∉ G}.Countable}) :
    ExtendsBounded U G := by
  rintro f hf ⟨M,hb⟩
  exact removable_lines ou og (fun b _ => rad b) par hf hb

end OMA.HodgeStein
