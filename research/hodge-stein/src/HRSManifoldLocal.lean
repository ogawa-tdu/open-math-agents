import HRSManifold

/-! Every punctured smooth locus in the isolated extension problem is
locally analytic in the ambient vector space. The components of the
difference from a holomorphic retraction give finite defining equations.
No conic symmetry is required. -/
noncomputable section
namespace OMA.HodgeStein
open OMA.HodgeLelong
open OAI.NumberTheory.Transcendence.Analytic
open Set Filter
open scoped Topology
variable {e n : ℕ} {C : Set (HomVec n)}

theorem punctured_retract (h : SmoothAway C e) {z : HomVec n} (hz : z ∈ C) (hn : z ≠ 0) :
    ∃ R : HomVec n → HomVec n, AnalyticAt ℂ R z ∧
      (∀ y, R y ∈ C \ {0}) ∧ ∀ᶠ y in 𝓝 z, y ∈ C ↔ R y = y := by
  let S := C \ {0}
  let x : S := ⟨z,hz,hn⟩
  obtain ⟨r,hr,left⟩ := ((punctured_manifold h).2 x).exists_retract
  let R : HomVec n → HomVec n := Subtype.val ∘ r
  refine ⟨R,hr.subtype_val.analyticAt,fun y => (r y).property,?_⟩
  have e : ∀ᶠ y in 𝓝[S] z, R y = y := by
    change ∀ᶠ y in 𝓝[S] x.val, R y = y
    rw [← map_nhds_subtype_val x]
    apply eventually_map.mpr
    filter_upwards [left] with y hy using congrArg Subtype.val hy
  filter_upwards [eventually_nhdsWithin_iff.mp e,isOpen_ne.mem_nhds hn] with y hy hn'
  exact ⟨fun hc => hy ⟨hc,hn'⟩,fun hm => hm ▸ (show R y ∈ C from (r y).property.1)⟩

theorem analytic_off (hc : IsClosed C) (h : SmoothAway C e) (z : HomVec n) (hn : z ≠ 0) :
    ∃ (m : ℕ) (f : Fin m → HomVec n → ℂ), (∀ i, AnalyticAt ℂ (f i) z) ∧
      ∀ᶠ y in 𝓝 z, y ∈ C ↔ ∀ i, f i y = 0 := by
  by_cases hz : z ∈ C
  · obtain ⟨R,hR,_,eq⟩ := punctured_retract h hz hn
    refine ⟨n+1,fun i y => R y i - y i,fun i => ?_,?_⟩
    · let P : HomVec n →L[ℂ] ℂ := ContinuousLinearMap.proj i
      exact ((P.analyticAt (R z)).comp hR).sub (P.analyticAt z)
    · filter_upwards [eq] with y hy
      exact hy.trans ⟨fun e i => sub_eq_zero.mpr (congrFun e i),
        fun e => funext fun i => sub_eq_zero.mp (e i)⟩
  · refine ⟨1,fun _ _ => 1,fun _ => analyticAt_const,?_⟩
    filter_upwards [hc.isOpen_compl.mem_nhds hz] with y hy
    exact iff_of_false hy (fun he => one_ne_zero (he 0))

end OMA.HodgeStein
