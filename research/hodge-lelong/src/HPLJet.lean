import HPLJetCriterion
import HMNormalDual

/-! The coordinates of the standard line span all first jets.
Inhomogeneous coordinates form a normalized lift. Its derivative is
injective because the original projective map is an immersion. -/

noncomputable section
namespace OMA.HodgeKodaira
open OMA.S_wp_hodge_conjecture OMA.HodgeLefschetz OMA.HodgePD OMA.HodgeCut OMA.HodgeFourCycles OMA.HodgeBlocks
open Set Filter
open scoped Topology
variable {n d : ℕ} {Y : Set (HSpace n)}


open OMA.HodgeGreen.Normal
variable {U : Set (HChartSpace d)} {g : HChartSpace d → (Fin (n+1) → ℂ)}
  {u : HChartSpace d}

theorem ratio_lift_injective (hg : HolLiftInto Y U g) (hu : u ∈ U)
    (hi : Function.Injective (fderiv ℝ (fun t => projPt (g t)) u))
    (i : Fin (n+1)) (hx : projPt (g u) ∈ chartOpen i) :
    Function.Injective (fderiv ℂ (fun t j => ratio i j (projPt (g t))) u) := by
  let f := fun t j => ratio i j (projPt (g t))
  have hg' := hg.2.1.differentiableAt (hg.1.mem_nhds hu)
  have hne : g u i ≠ 0 := (projPt_mem_chartOpen i _).mp hx
  have hc : ContinuousAt (fun t => g t i) u := (differentiableAt_pi.mp hg' i).continuousAt
  have ev : ∀ᶠ t in 𝓝 u, t ∈ U ∧ g t i ≠ 0 :=
    (hg.1.eventually_mem hu).and (hc.eventually_ne hne)
  obtain ⟨V,hV,ho,hv⟩ := mem_nhds_iff.mp ev
  have peq (t) (ht : t ∈ V) : projPt (f t) = projPt (g t) := by
    have eq : f t = (g t i)⁻¹ • g t := by
      funext j
      simp only [f,ratio_projPt,Pi.smul_apply,smul_eq_mul,div_eq_mul_inv,mul_comm]
    rw [eq,projPt_invariant (hg.2.2 t (hV ht).1).1 (inv_ne_zero (hV ht).2)]
  have hf : HolLiftInto Y V f := by
    refine ⟨ho,fun t ht => DifferentiableAt.differentiableWithinAt ?_,?_⟩
    · exact differentiableAt_pi.mpr fun j =>
        ratio_hol i j hg t (hV ht).1 ((projPt_mem_chartOpen _ _).mpr (hV ht).2)
    · intro t ht
      rw [peq t ht]
      refine ⟨fun e => ?_,(hg.2.2 t (hV ht).1).2⟩
      have hti : f t i = 1 := (ratio_projPt _ _ _).trans (div_self (hV ht).2)
      exact one_ne_zero (hti.symm.trans (congrFun e i))
  apply lift_injective hf hv
  have E : (fun y => projPt (f y)) =ᶠ[𝓝 u] (fun y => projPt (g y)) := by
    filter_upwards [ho.mem_nhds hv] with y hy using peq y hy
  rwa [E.fderiv_eq]

theorem standard_jet (hs : SmoothProj n d Y) (hg : HolLiftInto Y U g) (hu : u ∈ U)
    (hi : Function.Injective (fderiv ℝ (fun t => projPt (g t)) u))
    (i : Fin (n+1)) (hx : projPt (g u) ∈ chartOpen i) :
    JetSpanning (fun j => (coordinate hs j).val i (projPt (g u)))
      (fun j => fderiv ℂ (fun t => (coordinate hs j).val i (projPt (g t))) u) := by
  let f := fun t j => ratio i j (projPt (g t))
  have hf : DifferentiableAt ℂ f u :=
    differentiableAt_pi.mpr fun j => ratio_hol i j hg u hu hx
  have hcomp (j : Fin (n+1)) (v : HChartSpace d) :
      fderiv ℂ (fun t => f t j) u v = fderiv ℂ f u v j := by
    let P : (Fin (n+1) → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj j
    exact DFunLike.congr_fun (P.hasFDerivAt.comp u hf.hasFDerivAt).fderiv v
  have hc : (fun t => f t i) =ᶠ[𝓝 u] fun _ => (1:ℂ) := by
    have hn := (projPt_mem_chartOpen _ _).mp hx
    have h := hg.2.1.differentiableAt (hg.1.mem_nhds hu)
    have he : ContinuousAt (fun t => g t i) u := (differentiableAt_pi.mp h i).continuousAt
    filter_upwards [he.eventually_ne hn] with t ht
    exact (ratio_projPt _ _ _).trans (div_self ht)
  change JetSpanning (f u) (fun j => fderiv ℂ (fun t => f t j) u)
  apply jet_criterion
  intro t v h
  have ht := h i
  rw [hc.eq_of_nhds,hc.fderiv_eq,fderiv_const_apply,zero_apply,
    mul_one,add_zero] at ht
  subst t
  refine ⟨rfl,ratio_lift_injective hg hu hi i hx ?_⟩
  change fderiv ℂ f u v = fderiv ℂ f u 0
  rw [map_zero]
  funext j
  rw [← hcomp]
  simpa only [zero_mul,zero_add,Pi.zero_apply] using h j

end OMA.HodgeKodaira
