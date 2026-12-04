import HodgeFermatResidueDescentCharts
import HodgeSmoothStokesChain

/-! Tangential closedness on the official holomorphic Fermat charts annihilates
the boundary of every smooth rational five-chain carried by the cubic. -/
namespace OMA.FermatFourfold.Pham
open OMA.S_wp_hodge_conjecture OMA.HolomorphicSurface OMA.SmoothStokes Filter MeasureTheory
open scoped Topology
noncomputable section

/-- Vanishing of the exterior-derivative integral on one supported
smooth five-simplex, including all boundary points of its parameter domain. -/
theorem integral_extDeriv_supported_simplex {ω : AmbientForm (HSpace 5) 4}
    (closed : ∀ {U : Set (HChartSpace 4)} {g : HChartSpace 4 → Fin 6 → ℂ},
      HolLiftInto cubic U g → ∀ u ∈ U, ∀ v : Fin 5 → HChartSpace 4,
        extDeriv ω (projPt (g u)) (fun j => fderiv ℝ (fun t => projPt (g t)) u (v j)) = 0)
    {s : Simplex 5 (HSpace 5)} (hs : IsSmoothSimplex s) (hx : ∀ t, s t ∈ cubic) :
    simplexIntegral (extDeriv ω) s = 0 := by
  let e := simplexExtension s
  let S := OMA.S_wp_hodge_conjecture.stdSimplex 5
  have de : Differentiable ℝ e := by
    simpa only [e,simplexExtension,dif_pos hs] using (hs.choose_spec.1 1).differentiable (by simp)
  have im : Set.MapsTo e S cubic := by
    intro t ht
    obtain ⟨b,rfl⟩ := affineSimplex_barycentric ht
    simpa only [e,simplexExtension_agrees hs] using hx b
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro t ht
  obtain ⟨U,g,p,hg,hu,dp,hinv⟩ := ResidueCharts.local_coordinates (im ht)
  let f := fun q => projPt (g q)
  have df : DifferentiableAt ℝ f (p (e t)) := differentiableAt_lift hg hu
  have eqOn : (f ∘ (p ∘ e)) =ᶠ[𝓝[S] t] e := by
    filter_upwards [((de t).continuousAt.tendsto.eventually hinv).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with y hy hS using hy (im hS)
  have eqPt := eqOn.eq_of_nhdsWithin ht
  have hd := df.hasFDerivAt.comp t (dp.comp t (de t)).hasFDerivAt
  have hderiv := (hd.hasFDerivWithinAt.congr_of_eventuallyEq eqOn.symm eqPt.symm).fderivWithin
    (uniqueDiff_simplex 5 t ht)
  rw [(de t).fderivWithin (uniqueDiff_simplex 5 t ht)] at hderiv
  let v (i : Fin 5) := fderiv ℝ (p ∘ e) t (Pi.single i (1:ℝ))
  change extDeriv ω (e t) (fun i => fderiv ℝ e t (Pi.single i (1:ℝ))) = 0
  rw [hderiv]
  exact (congrArg (fun z => extDeriv ω z (fun i => fderiv ℝ f (p (e t)) (v i))) eqPt).symm.trans
    (closed hg _ hu v)

/-- Stokes on the Fermat cubic for arbitrary globally C¹, tangentially closed
four-forms, using the official rational singular chains and official period. -/
theorem period_boundary_of_tangentially_closed {ω : AmbientForm (HSpace 5) 4}
    (hω : ContDiff ℝ 1 ω)
    (closed : ∀ {U : Set (HChartSpace 4)} {g : HChartSpace 4 → Fin 6 → ℂ},
      HolLiftInto cubic U g → ∀ u ∈ U, ∀ v : Fin 5 → HChartSpace 4,
        extDeriv ω (projPt (g u)) (fun j => fderiv ℝ (fun t => projPt (g t)) u (v j)) = 0)
    {b : Chain 5 (HSpace 5)} (hb : IsSmoothChain b) (hx : ChainIn cubic b) :
    period ω (boundary 4 b) = 0 := by
  rw [← chainIntegral_eq_period,stokes_chain ω hω b hb]
  apply Finset.sum_eq_zero
  intro s hs
  have hn := Finsupp.mem_support_iff.mp hs
  change (b s : ℂ) * simplexIntegral (extDeriv ω) s = 0
  rw [integral_extDeriv_supported_simplex closed (hb s hn) (hx s hn),mul_zero]

/-- Every official off-diagonal degree-four test on the Fermat cubic satisfies
the smooth singular Stokes condition. -/
theorem period_boundary_of_test {ω : AmbientForm (HSpace 5) 4} (hω : OffDiagonalTest cubic 4 2 ω)
    {b : Chain 5 (HSpace 5)} (hb : IsSmoothChain b) (hx : ChainIn cubic b) :
    period ω (boundary 4 b) = 0 := by
  obtain ⟨h,a,b',hab,hne,hc⟩ := hω
  exact period_boundary_of_tangentially_closed (h 1)
    (fun hg u hu => (hc _ _ hg u hu).1) hb hx

end
end OMA.FermatFourfold.Pham
