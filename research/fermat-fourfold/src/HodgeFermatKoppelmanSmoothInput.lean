import HodgeFermatKoppelmanGlobalPrimitive

/-! A smooth global top form localizes to a smooth compactly supported
scalar input for the two-point kernel. -/
namespace OMA.FermatFourfold.Pham.KoppelmanOff
open OMA.S_wp_hodge_conjecture ResidueCharts Martinelli Filter Set
open scoped ContDiff Topology
noncomputable section

theorem weightedTopCoeff_smooth (P : ChartPartition fermatChart) (f : ProjectiveTopForm)
    (hf : ∀ A : ProjectiveChart, ContDiffOn ℝ ∞ (f.coeff A) A.target) (i : P.indices) :
    ContDiff ℝ ∞ (weightedTopCoeff P f i) := by
  apply contDiff_iff_contDiffAt.mpr
  intro a
  by_cases ha : a ∈ i.val.target
  · have hpoint : ContDiffAt ℝ ∞ i.val.point a := by
      exact contDiffAt_infty.mpr fun n => ((i.val.point_smoothOn n).contDiffAt (i.val.hol.1.mem_nhds ha))
    have hw := Complex.ofRealCLM.contDiff.contDiffAt.comp a ((P.smooth i).contDiffAt.comp a hpoint)
    apply (hw.mul ((hf i).contDiffAt (i.val.hol.1.mem_nhds ha))).congr_of_eventuallyEq
    filter_upwards [i.val.hol.1.mem_nhds ha] with z hz
    have hz' : z ∈ (fermatChart i).target := hz
    simp only [weightedTopCoeff,indicator_of_mem hz,ChartPartition.chartWeight,chartTest,
      indicator_of_mem hz',Complex.real_smul,mul_one,i.val.symm_coe hz]
    rfl
  · have hs := (weightedTopCoeff_spec P f i).2.2
    exact (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp (fun h => ha (hs h)))

end
end OMA.FermatFourfold.Pham.KoppelmanOff
