import HRSBounded
import HPLVertex

/-! The isolated point extension conclusion for a submanifold presented
near its missing point as a graph over a punctured neighborhood. This
case needs neither scaling invariance nor an a priori growth condition. -/

noncomputable section
namespace OMA.HodgeStein
open Filter Set OMA.HodgeLelong
open scoped Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {n m : ℕ} {C : Set (HomVec n)} {f : E → Fin m → ℂ}

theorem graph_extension (hc : IsClosed C) (ha : (0 : HomVec n) ∈ closure (C \ {0}))
    (A : HomVec n ≃L[ℂ] E × (Fin m → ℂ)) (dim : 1 < Module.finrank ℂ E)
    (df : ∀ᶠ x in 𝓝[≠] (0 : E), DifferentiableAt ℂ f x)
    (graph : ∀ᶠ z in 𝓝[≠] (0 : HomVec n), z ∈ C ↔
      (A z).1 ≠ 0 ∧ (A z).2 = f (A z).1) :
    ∃ F : Fin m → HomVec n → ℂ, (∀ i, AnalyticAt ℂ (F i) 0) ∧
      ∀ᶠ z in 𝓝 0, z ∈ C ↔ ∀ i, F i z = 0 := by
  obtain ⟨g,hg,he⟩ := hartogs_point dim df
  let p := (ContinuousLinearMap.fst ℂ E (Fin m → ℂ)).comp A.toContinuousLinearMap
  let q := (ContinuousLinearMap.snd ℂ E (Fin m → ℂ)).comp A.toContinuousLinearMap
  let G := fun z => q z - g (p z)
  have hG : AnalyticAt ℂ G 0 :=
    (q.analyticAt _).sub (hg.comp_of_eq (p.analyticAt _) (map_zero p))
  have near : ∀ᶠ z in 𝓝 (0 : HomVec n), z ≠ 0 →
      (z ∈ C ↔ p z ≠ 0 ∧ G z = 0) := by
    have hp : Tendsto p (𝓝 0) (𝓝 0) := by simpa using p.continuous.tendsto 0
    filter_upwards [eventually_nhdsWithin_iff.mp graph,
      hp.eventually (eventually_nhdsWithin_iff.mp he)] with z hz hez
    intro hn
    rw [hz hn]
    exact and_congr_right fun h => by
      change q z = f (p z) ↔ q z - g (p z) = 0
      rw [sub_eq_zero,hez h]
  have zero : G 0 = 0 := by
    by_contra hn
    obtain ⟨z,⟨hz,hne⟩,hC,hz0⟩ := mem_closure_iff_nhds.mp ha _
      (inter_mem near (hG.continuousAt.eventually_ne hn))
    exact hne ((hz hz0).mp hC).2
  refine ⟨fun i z => G z i,fun i =>
    ((ContinuousLinearMap.proj i : (Fin m → ℂ) →L[ℂ] ℂ).analyticAt _).comp hG,?_⟩
  filter_upwards [near] with z hz
  rw [show (∀ i, G z i = 0) ↔ G z = 0 from funext_iff.symm]
  by_cases hn : z = 0
  · subst z
    exact iff_of_true (closure_minimal sdiff_subset hc ha) zero
  rw [hz hn]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  intro h0
  have eq : g 0 = 0 := by
    simpa [G] using zero
  have hq : q z = 0 := by rw [sub_eq_zero.mp h,h0,eq]
  exact hn (A.injective ((Prod.ext h0 hq : A z = 0).trans (map_zero A).symm))

end OMA.HodgeStein
