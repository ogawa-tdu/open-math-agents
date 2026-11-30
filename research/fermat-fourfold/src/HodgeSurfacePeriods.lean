import HodgeSurfaceLift
import HodgeSurfaceTangent
import Mathlib.Analysis.Calculus.TangentCone.Real

/-! # Periods of smooth chains carried by a holomorphic surface

The official simplex integral uses a chosen smooth extension. Its derivative is forced
even on the boundary because the affine integration simplex is a set of unique
differentiability. Local chart coordinates therefore suffice to compute the integrand.
-/

namespace OMA.HolomorphicSurface

open OMA.S_wp_hodge_conjecture Filter MeasureTheory
open scoped Topology

theorem pullback_eq_zero {n r : ℕ} {X : Set (HSpace n)} {ω : AmbientForm (HSpace n) 4}
    (hω : OffDiagonalTest X (2+r) 2 ω) {U : Set (HChartSpace 2)}
    {g : HChartSpace 2 → Fin (n+1) → ℂ} (hg : HolLiftInto X U g) {u} (hu : u ∈ U) :
    (ω (projPt (g u))).compContinuousLinearMap (fderiv ℝ (fun t => projPt (g t)) u) = 0 := by
  obtain ⟨a,b,hab,hne,rot⟩ := rotation_on_smaller_lifts (s := 2) (r := r) hω
  exact HodgeSurfaceTangent.eq_zero_of_offDiagonal hab hne _ (rot hg u hu)

theorem uniqueDiffOn_simplex : UniqueDiffOn ℝ (OMA.S_wp_hodge_conjecture.stdSimplex 4) := by
  apply uniqueDiffOn_convex
  · intro x hx y hy a b ha hb hab
    constructor
    · intro i
      exact add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
    · change ∑ i, (a * x i + b * y i) ≤ 1
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      simpa only [mul_one, hab] using
        add_le_add (mul_le_mul_of_nonneg_left hx.2 ha) (mul_le_mul_of_nonneg_left hy.2 hb)
  · let c : Param 4 := fun _ => 1/8
    refine ⟨c, mem_interior_iff_mem_nhds.mpr ?_⟩
    have hpos : ∀ᶠ x in 𝓝 c, ∀ i, 0 < x i := by
      apply eventually_all.mpr
      intro i
      exact (continuous_apply i).continuousAt (Ioi_mem_nhds (by norm_num [c] : 0 < c i))
    have hlt : ∀ᶠ x in 𝓝 c, ∑ i, x i < 1 := by
      have hs : Continuous (fun x : Param 4 => ∑ i, x i) := by fun_prop
      exact hs.continuousAt (Iio_mem_nhds (by norm_num [c] : ∑ i, c i < 1))
    filter_upwards [hpos, hlt] with x hx hs using ⟨fun i => (hx i).le, hs.le⟩

/-- Every point of the affine integration domain has its original barycentric parameters. -/
theorem affineSimplex_barycentric {j : ℕ} {x : Param j}
    (hx : x ∈ OMA.S_wp_hodge_conjecture.stdSimplex j) :
    ∃ b : BarySimplex j, (fun i => b.val i.succ) = x := by
  refine ⟨⟨Fin.cons (1 - ∑ i, x i) x, ?_⟩, rfl⟩
  constructor
  · intro i
    exact Fin.cases (sub_nonneg.mpr hx.2) (fun k => hx.1 k) i
  · simp [Fin.sum_univ_succ]

theorem simplexExtension_agrees {j n} {s : Simplex j (HSpace n)}
    (hs : IsSmoothSimplex s) (b : BarySimplex j) :
    simplexExtension s (fun i => b.val i.succ) = s b := by
  simpa only [simplexExtension, dif_pos hs] using hs.choose_spec.2 b

theorem extension_mapsTo {n} {S : Set (HSpace n)} {s : Simplex 4 (HSpace n)}
    (hs : IsSmoothSimplex s) (hS : ∀ t, s t ∈ S) :
    Set.MapsTo (simplexExtension s) (OMA.S_wp_hodge_conjecture.stdSimplex 4) S := by
  intro x hx
  obtain ⟨b, rfl⟩ := affineSimplex_barycentric hx
  simpa only [simplexExtension_agrees hs] using hS b

/-- A smooth singular simplex carried by a surface with local holomorphic coordinates
has zero official period against every off-diagonal degree-four test. -/
theorem simplexPeriod_eq_zero {n r : ℕ} {X S : Set (HSpace n)} (charts : HasSurfaceCharts X S)
    {ω : AmbientForm (HSpace n) 4} (hω : OffDiagonalTest X (2+r) 2 ω)
    {s : Simplex 4 (HSpace n)} (hs : IsSmoothSimplex s) (hS : ∀ t, s t ∈ S) :
    simplexPeriod ω s = 0 := by
  let e := simplexExtension s
  have de : Differentiable ℝ e := by
    simpa only [e, simplexExtension, dif_pos hs] using (hs.choose_spec.1 1).differentiable (by simp)
  have heS := extension_mapsTo hs hS
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro t ht
  obtain ⟨U,g,p,hg,hu,dp,hinv⟩ := charts (e t) (heS ht)
  let f := fun q => projPt (g q)
  have df : DifferentiableAt ℝ f (p (e t)) := differentiableAt_lift hg hu
  have dpe := dp.comp t (de t)
  have eqOn : (f ∘ (p ∘ e)) =ᶠ[𝓝[OMA.S_wp_hodge_conjecture.stdSimplex 4] t] e := by
    filter_upwards [((de t).continuousAt.tendsto.eventually hinv).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with y hy hyS using hy (heS hyS)
  have eqPt := eqOn.eq_of_nhdsWithin ht
  have dfull := df.hasFDerivAt.comp t dpe.hasFDerivAt
  have hderiv := (dfull.hasFDerivWithinAt.congr_of_eventuallyEq eqOn.symm eqPt.symm).fderivWithin
    (uniqueDiffOn_simplex t ht)
  rw [(de t).fderivWithin (uniqueDiffOn_simplex t ht)] at hderiv
  have zeroForm := pullback_eq_zero hω hg hu
  let v (i : Fin 4) := fderiv ℝ (p ∘ e) t (Pi.single i (1 : ℝ))
  have hval := DFunLike.congr_fun zeroForm v
  change (ω (f (p (e t)))) (fun i => fderiv ℝ f (p (e t)) (v i)) = 0 at hval
  change (ω (e t)) (fun i => fderiv ℝ e t (Pi.single i (1 : ℝ))) = 0
  rw [hderiv]
  change (ω (e t)) (fun i => fderiv ℝ f (p (e t)) (v i)) = 0
  exact (congrArg (fun x => (ω x) (fun i => fderiv ℝ f (p (e t)) (v i))) eqPt).symm.trans hval

/-- All smooth rational four-chains carried by the surface pass the official period test. -/
theorem period_eq_zero {n r : ℕ} {X S : Set (HSpace n)} (charts : HasSurfaceCharts X S)
    {ω : AmbientForm (HSpace n) 4} (hω : OffDiagonalTest X (2+r) 2 ω)
    {c : Chain 4 (HSpace n)} (hs : IsSmoothChain c) (hS : ChainIn S c) : period ω c = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro s h
  have hn := Finsupp.mem_support_iff.mp h
  change (c s : ℂ) * simplexPeriod ω s = 0
  rw [simplexPeriod_eq_zero charts hω (hs s hn) (hS s hn), mul_zero]

end OMA.HolomorphicSurface
