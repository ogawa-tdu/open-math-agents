import HodgeFermatResiduePotentialTest
import HodgeFermatInfinityFibres
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! A neighborhood solution of the six Fermat chart equations gives a global
ambient potential. A smooth Urysohn function leaves a whole neighborhood of
the cubic unchanged, so the exterior derivatives also agree there. -/
namespace OMA.FermatFourfold.Pham.GlobalResidue
open OMA.S_wp_hodge_conjecture ClosedChart Set Filter
open scoped Topology Manifold
noncomputable section

/-- Extend a smooth vector-valued germ around a closed subset of a
finite-dimensional real vector space to a smooth map on the whole space. -/
theorem extend_smooth_germ {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {X U : Set E} (hX : IsClosed X) (hU : IsOpen U) (hinc : X ⊆ U)
    {B : E → F} (hB : ∀ k : ℕ, ContDiffOn ℝ k B U) :
    ∃ B' : E → F, (∀ k : ℕ, ContDiff ℝ k B') ∧ B' =ᶠ[𝓝ˢ X] B := by
  obtain ⟨f,h₀,h₁,_⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
    (𝓘(ℝ,E)) (n := ⊤) hU.isClosed_compl hX (Set.disjoint_left.mpr (fun x hu hx => hu (hinc hx)))
  let B' (x : E) := f x • B x
  refine ⟨B',fun k => contDiff_iff_contDiffAt.mpr (fun x => ?_),?_⟩
  · by_cases hx : x ∈ U
    · have hf : ContDiff ℝ k f := f.contMDiff.contDiff.of_le (by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤))
      exact hf.contDiffAt.smul ((hB k x hx).contDiffAt (hU.mem_nhds hx))
    · apply (contDiffAt_const (c := (0:F))).congr_of_eventuallyEq
      filter_upwards [h₀.filter_mono (nhds_le_nhdsSet (show x ∈ Uᶜ from hx))] with y hy
      simp [B',hy]
  · filter_upwards [h₁] with x hx
    simp [B',hx]

/-- The potential conditions with regularity required only on an ambient
open neighborhood. The two equations are evaluated on the original six charts. -/
structure ChartPotentialOn (U : Set (HSpace 5)) (B : AmbientForm (HSpace 5) 3) : Prop where
  smooth : ∀ k : ℕ, ContDiffOn ℝ k B U
  pure : ∀ j y, level y ∈ Complex.slitPlane → ∀ (a : ℂ) (v : Fin 3 → W),
    chartPull (swapChart j) B y (fun i => a • v i) = a^3 * chartPull (swapChart j) B y v
  derivative : ∀ j y, level y ∈ Complex.slitPlane → ∀ v : Fin 4 → W,
    (chartPull (swapChart j) (extDeriv B) y v +
      chartPull (swapChart j) (extDeriv B) y (fun i => Complex.I • v i)) / 2 =
      chartPull (swapChart j) correction y v

/-- An ambient potential on any open neighborhood of the cubic that solves
the chart equations admits a global solution agreeing on a neighborhood of X. -/
theorem ChartPotentialOn.exists_global {U : Set (HSpace 5)} {B : AmbientForm (HSpace 5) 3}
    (hB : ChartPotentialOn U B) (hU : IsOpen U) (hc : cubic ⊆ U) :
    ∃ B' : AmbientForm (HSpace 5) 3, ChartPotential B' ∧ B' =ᶠ[𝓝ˢ cubic] B := by
  obtain ⟨B',hs,he⟩ := extend_smooth_germ Infinity.cubic_compact.isClosed hU hc hB.smooth
  have atChart (j : Fin 6) (y : W) (hy : level y ∈ Complex.slitPlane) :
      B' =ᶠ[𝓝 (param (swapChart j) y)] B :=
    he.filter_mono (nhds_le_nhdsSet (param_mem _ (Complex.slitPlane_ne_zero hy)))
  refine ⟨B',⟨hs,?_,?_⟩,he⟩
  · intro j y hy a v
    simpa only [chartPull,(atChart j y hy).self_of_nhds] using hB.pure j y hy a v
  · intro j y hy v
    simpa only [chartPull,(atChart j y hy).extDeriv_eq] using hB.derivative j y hy v

end
end OMA.FermatFourfold.Pham.GlobalResidue
