import HodgeFermatKoppelmanGlobalRegular
import HodgeFermatKoppelmanSmoothInput
import HodgeFermatKoppelmanSmoothFar
import HodgeFermatKoppelmanSmoothProfileIntegral

/-! Smoothness of the projective integral in top antiholomorphic degree. -/
namespace OMA.FermatFourfold.Pham.KoppelmanOff
open ResidueCharts Martinelli MeasureTheory Metric
open scoped ContDiff Topology
noncomputable section

/-- In a common chart, at every finite order only the smooth angular profile
is differentiated in the translated near integral. -/
theorem sameChart_primitive_CN (A : ProjectiveChart) (n : ℕ) {g : V → ℂ} (hg : ContDiff ℝ n g)
    (hs : HasCompactSupport g) (ht : tsupport g ⊆ A.target) {x : V} (hx : x ∈ A.target) :
    ContDiffAt ℝ n (sourcePrimitive A A g) x := by
  apply of_frameEvaluations_order
  intro b
  apply sameChart_primitive_eval_of_split A n hg.continuous hs ht hx b
  · apply profileIntegral_CN n (fun q => g q.2.1 * graphProfile A b q)
    intro u hu
    have hne : u ≠ 0 := by rintro rfl; simp at hu
    exact (hg.contDiffAt.comp _ (contDiffAt_fst.comp _ contDiffAt_snd)).mul
      (graphProfile_smoothAt A b hx hne n)
  · exact fun _ hr => farIntegral_CN A n hg hs ht hx hr

theorem sourcePrimitive_smooth (A B : ProjectiveChart) {g : V → ℂ} (hg : ContDiff ℝ ∞ g)
    (hs : HasCompactSupport g) (ht : tsupport g ⊆ A.target) {y : V} (hy : y ∈ B.target) :
    ContDiffAt ℝ ∞ (sourcePrimitive A B g) y := by
  apply contDiffAt_infty.mpr
  intro n
  have hn := contDiff_infty.mp hg n
  exact sourcePrimitive_CN_of_sameChart A B n hn hs ht (fun _ hx =>
    sameChart_primitive_CN A n hn hs ht hx) hy

/-- Every finite subordinate source partition gives smooth target
representatives of the same global primitive. -/
theorem globalPrimitive_smooth (P : ChartPartition fermatChart) (f : ProjectiveTopForm)
    (hf : ∀ A : ProjectiveChart, ContDiffOn ℝ ∞ (f.coeff A) A.target) (B : ProjectiveChart) :
    ContDiffOn ℝ ∞ ((globalPrimitive P f).chart B) B.target := by
  intro y hy
  apply ContDiffAt.contDiffWithinAt
  change ContDiffAt ℝ ∞ (fun z => ∑ i : P.indices, sourcePrimitive i B (weightedTopCoeff P f i) z) y
  apply ContDiffAt.sum
  intro i _
  obtain ⟨_,hk,ht⟩ := weightedTopCoeff_spec P f i
  exact sourcePrimitive_smooth i B (weightedTopCoeff_smooth P f hf i) hk ht hy

theorem projectiveTopHomotopy_smooth (f : ProjectiveTopForm)
    (hf : ∀ A : ProjectiveChart, ContDiffOn ℝ ∞ (f.coeff A) A.target) (B : ProjectiveChart) :
    ContDiffOn ℝ ∞ ((projectiveTopHomotopy f).chart B) B.target :=
  globalPrimitive_smooth projectivePartition f hf B

end
end OMA.FermatFourfold.Pham.KoppelmanOff
