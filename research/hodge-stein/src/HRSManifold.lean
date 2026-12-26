import HRSManifoldChart
import OAI.NumberTheory.Transcendence.Geo.Analytic.SCV
import OAI.NumberTheory.Transcendence.Geo.An.IFT

/-! Complex manifold and ambient immersion on the punctured set.
The analytic inverse is obtained from the immersion criterion and the
neighborhood property of the chart, without requiring a holomorphic
inverse in the input definition. -/
noncomputable section
namespace OMA.HodgeStein
open OMA.S_wp_hodge_conjecture OMA.HodgeLelong
open OAI.NumberTheory.Transcendence.Analytic
open Set Filter
open scoped Topology
variable {e n : ℕ} {C : Set (HomVec n)}

theorem punctured_point (h : SmoothAway C e) (x : ↥(C \ {0})) :
    HasDim x (1+e) ∧ HolImmersionAt Subtype.val x := by
  obtain ⟨u,p,eq,openAt,hd,hi⟩ := punctured_chart h x
  have ha : AnalyticAt ℂ (Subtype.val ∘ p) u := analyticAt_iff.mpr hd
  have hm := HolImmersionAt.of_fderiv_injective (holAt_of_analyticAt ha) hi
  have hp : HolImmersionAt p u :=
    HolImmersionAt.of_comp regAt_subtype_val (regAt_subtype.mpr hm.holAt) hm
  have iso : HolIsoAt p u := HolIsoAt.of_map_nhds hp (by rwa [eq])
  rw [← eq]
  exact ⟨iso.hasDim_iff.mp ((pureDim_complex.prod (pureDim_cn e)) u),
    iso.holImmersionAt_comp_iff.mp hm⟩

theorem punctured_manifold (h : SmoothAway C e) :
    CManifold (↥(C \ {0})) ∧ ∀ x : ↥(C \ {0}), HolImmersionAt Subtype.val x :=
  ⟨⟨fun x => ⟨_,(punctured_point h x).1⟩⟩,fun x => (punctured_point h x).2⟩

end OMA.HodgeStein
