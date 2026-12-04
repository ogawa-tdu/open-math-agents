import HodgeFermatMartinelliFiniteDiagonal
import HodgeFermatMartinelliAtlas

/-! The scalar diagonal term of the Koppelman formula on the Fermat cubic,
assembled from a finite smooth partition and its intrinsic projective charts. -/
namespace OMA.FermatFourfold.Pham.Martinelli
open OMA.S_wp_hodge_conjecture ResidueCharts MeasureTheory
noncomputable section

abbrev fermatChart (A : ProjectiveChart) := A.toOpenPartialHomeomorph

/-- A fixed finite partition by smooth ambient functions, chosen using compactness. -/
def projectivePartition : ChartPartition fermatChart :=
  (chartPartition_exists fermatChart exists_projectiveChart).some

def ChartwiseC1 (f : cubic → ℂ) : Prop :=
  ∀ A : ProjectiveChart, ContDiffOn ℝ 1 (fun y => f ((fermatChart A).symm y)) (fermatChart A).target

/-- Every subordinate finite chart partition gives the same unit diagonal term. -/
theorem projective_diagonal (P : ChartPartition fermatChart) {f : cubic → ℂ}
    (hf : ChartwiseC1 f) (x : cubic) : P.pairing f x = f x :=
  P.pairing_eq ProjectiveChart.symm_smoothOn (fun i => hf i) x

theorem projective_diagonal_ambient {f : HSpace 5 → ℂ} (hf : ContDiff ℝ 1 f) (x : cubic) :
    projectivePartition.pairing (fun q => f q.val) x = f x :=
  projective_diagonal _ (fun A => hf.comp_contDiffOn A.symm_smoothOn) x

/-- Testing in both variables realizes the diagonal pushforward in the product
of the projective cubic with itself. The center can carry any finite Borel measure. -/
theorem projective_diagonal_measure (μ : Measure cubic) [IsFiniteMeasure μ]
    {Φ : cubic × cubic → ℂ} (hΦ : Continuous Φ) (hs : ∀ x, ChartwiseC1 (fun y => Φ (x,y))) :
    Integrable (fun x => projectivePartition.pairing (fun y => Φ (x,y)) x) μ ∧
    (∫ x, projectivePartition.pairing (fun y => Φ (x,y)) x ∂μ) =
      ∫ q, Φ q ∂(Measure.map (fun x : cubic => (x,x)) μ) :=
  ⟨projectivePartition.integrable_pairing ProjectiveChart.symm_smoothOn μ hΦ (fun x i => hs x i),
   projectivePartition.integral_eq_diagonal ProjectiveChart.symm_smoothOn μ hΦ (fun x i => hs x i)⟩

end
end OMA.FermatFourfold.Pham.Martinelli
