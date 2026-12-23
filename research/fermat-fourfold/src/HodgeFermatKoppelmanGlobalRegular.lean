import HodgeFermatKoppelmanGlobalHomotopy
import HodgeFermatKoppelmanMixedRegular
import HodgeFermatKoppelmanWeakRegular
import HodgeFermatKoppelmanLinearity

/-! The projective Koppelman operator is a classical right inverse in
antiholomorphic top degree on the Fermat cubic fourfold. -/
namespace OMA.FermatFourfold.Pham.KoppelmanOff
open ResidueCharts Martinelli
noncomputable section

theorem globalPrimitive_C1 (P : ChartPartition fermatChart) (f : ProjectiveTopForm)
    (B : ProjectiveChart) : ContDiffOn ℝ 1 ((globalPrimitive P f).chart B) B.target := by
  intro y hy
  apply ContDiffAt.contDiffWithinAt
  change ContDiffAt ℝ 1 (fun z => ∑ i : P.indices, sourcePrimitive i B (weightedTopCoeff P f i) z) y
  apply ContDiffAt.sum
  intro i _
  obtain ⟨hg,hk,ht⟩ := weightedTopCoeff_spec P f i
  exact sourcePrimitive_C1 i B hg hk ht hy

/-- The normalized projective integral solves the top-degree Dolbeault
equation on all tangent tuples, also at points inside the source support. -/
theorem dbar_globalPrimitive (P : ChartPartition fermatChart) (f : ProjectiveTopForm)
    (B : ProjectiveChart) {y : V} (hy : y ∈ B.target) (v : Fin 4 → V) :
    dbarThree ((globalPrimitive P f).chart B) y v =
      f.coeff B y * ProjectiveChart.antiTopFrame v := by
  apply dbar_of_weak_identity B _ f _ (globalPrimitive_weak P f B) hy v
  intro j
  exact (ContinuousAlternatingMap.apply ℝ V ℂ (fluxTriple (ContinuousLinearEquiv.refl ℂ V) j)).contDiff.comp_contDiffOn
    (globalPrimitive_C1 P f B)

/-- The public operator uses the existing partition chosen by compactness.
Its values in chart domains are independent of that choice. -/
def projectiveTopHomotopy (f : ProjectiveTopForm) : ProjectiveThreeForm :=
  globalPrimitive projectivePartition f

theorem projectiveTopHomotopy_eq (P : ChartPartition fermatChart) (f : ProjectiveTopForm)
    (B : ProjectiveChart) {y : V} (hy : y ∈ B.target) :
    (projectiveTopHomotopy f).chart B y = (globalPrimitive P f).chart B y :=
  globalPrimitive_partition_independent projectivePartition P f B hy

theorem projective_top_homotopy (f : ProjectiveTopForm) (B : ProjectiveChart)
    {y : V} (hy : y ∈ B.target) (v : Fin 4 → V) :
    dbarThree ((projectiveTopHomotopy f).chart B) y v =
      f.coeff B y * ProjectiveChart.antiTopFrame v :=
  dbar_globalPrimitive projectivePartition f B hy v

end
end OMA.FermatFourfold.Pham.KoppelmanOff
