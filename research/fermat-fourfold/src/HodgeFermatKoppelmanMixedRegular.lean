import HodgeFermatKoppelmanPrimitiveRegular

/-! Regularity of the actual source primitive in an arbitrary target chart.
On a source overlap it is the pullback of the same-chart integral. Away
from the compact source support the joint kernel is regular. -/
namespace OMA.FermatFourfold.Pham.KoppelmanOff
open ResidueCharts Martinelli MeasureTheory Filter Set
open scoped Topology
noncomputable section

theorem sourcePrimitive_C1_of_sameChart (A B : ProjectiveChart) {g : V → ℂ}
    (hg : ContDiff ℝ 1 g) (hs : HasCompactSupport g) (ht : tsupport g ⊆ A.target)
    (hAA : ∀ x ∈ A.target, ContDiffAt ℝ 1 (sourcePrimitive A A g) x)
    {y : V} (hy : y ∈ B.target) : ContDiffAt ℝ 1 (sourcePrimitive A B g) y :=
  sourcePrimitive_CN_of_sameChart A B 1 hg hs ht hAA hy

/-- The source-integrated projective kernel is C¹ throughout any target
chart, including where it meets the integration support. -/
theorem sourcePrimitive_C1 (A B : ProjectiveChart) {g : V → ℂ} (hg : ContDiff ℝ 1 g)
    (hs : HasCompactSupport g) (ht : tsupport g ⊆ A.target) {y : V} (hy : y ∈ B.target) :
    ContDiffAt ℝ 1 (sourcePrimitive A B g) y :=
  sourcePrimitive_C1_of_sameChart A B hg hs ht (fun _ hx => sameChart_primitive_C1 A hg hs ht hx) hy

end
end OMA.FermatFourfold.Pham.KoppelmanOff
