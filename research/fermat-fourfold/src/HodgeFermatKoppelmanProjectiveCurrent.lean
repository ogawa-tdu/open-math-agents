import HodgeFermatKoppelmanChartDiagonal
import HodgeFermatMartinelliGluing

/-! The scalar diagonal current on the projective cubic obtained by testing
the genuine Leray chart forms and differentiating partition-weighted inputs. -/
namespace OMA.FermatFourfold.Pham.KoppelmanOff
open OMA.S_wp_hodge_conjecture ResidueCharts Martinelli MeasureTheory Set
open scoped Topology ContDiff
noncomputable section
set_option maxRecDepth 4096

def leraySubordinatePairing (A : ProjectiveChart) (f : cubic → ℂ) (x : cubic) : ℂ := by
  classical
  let e := fermatChart A
  exact if x ∈ e.source then lerayChartPairing A (chartTest e f) (e x) else 0

theorem leraySubordinatePairing_eq (A : ProjectiveChart) {f : cubic → ℂ}
    (hs : tsupport f ⊆ (fermatChart A).source)
    (hf : ContDiffOn ℝ 1 (fun y => f ((fermatChart A).symm y)) A.target)
    (x : cubic) : leraySubordinatePairing A f x = f x := by
  classical
  let : CompactSpace cubic := isCompact_iff_compactSpace.mp Infinity.cubic_compact
  let e := fermatChart A
  change (if x ∈ e.source then lerayChartPairing A (chartTest e f) (e x) else 0) = f x
  by_cases hx : x ∈ e.source
  · obtain ⟨hc,hK,hsub⟩ := chartTest_spec e hs hf
    rw [if_pos hx, lerayChartPairing_eq A (e.map_source hx) hK hsub hc.contDiffOn
      (fun _ _ hout => image_eq_zero_of_notMem_tsupport hout)]
    simp [chartTest, indicator_of_mem (e.map_source hx), e.left_inv hx]
  · rw [if_neg hx, image_eq_zero_of_notMem_tsupport (fun h => hx (hs h))]

def lerayProjectivePairing (P : ChartPartition fermatChart) (f : cubic → ℂ) (x : cubic) : ℂ :=
  ∑ i : P.indices, leraySubordinatePairing i (fun q => P.weight i q • f q) x

/-- Every finite subordinate partition gives evaluation of the scalar test,
with the target integrated against the actual chart kernels. -/
theorem lerayProjectivePairing_eq (P : ChartPartition fermatChart) {f : cubic → ℂ}
    (hf : ChartwiseC1 f) (x : cubic) : lerayProjectivePairing P f x = f x := by
  have hterm (i : P.indices) :
      leraySubordinatePairing i (fun q => P.weight i q • f q) x = P.weight i x • f x := by
    apply leraySubordinatePairing_eq
    · exact (tsupport_smul_subset_left (fun q : cubic => P.weight i q) f).trans
        ((tsupport_comp_subset_preimage (f := Subtype.val) (P.weight i) continuous_subtype_val).trans
          (P.subordinate i))
    · exact (((P.smooth i).of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).comp_contDiffOn
        i.val.symm_smoothOn).smul (hf i)
  simp only [lerayProjectivePairing, hterm, ← Finset.sum_smul, P.sum_one, one_smul]

theorem lerayProjectivePairing_partition_independent (P Q : ChartPartition fermatChart)
    {f : cubic → ℂ} (hf : ChartwiseC1 f) (x : cubic) :
    lerayProjectivePairing P f x = lerayProjectivePairing Q f x :=
  (lerayProjectivePairing_eq P hf x).trans (lerayProjectivePairing_eq Q hf x).symm

/-- Integrating the chartwise scalar current in the source gives precisely
the pushforward of the source measure under the diagonal embedding. -/
theorem lerayProjectivePairing_diagonal_measure (P : ChartPartition fermatChart)
    (μ : Measure cubic) [IsFiniteMeasure μ] {Φ : cubic × cubic → ℂ} (hΦ : Continuous Φ)
    (hs : ∀ x, ChartwiseC1 (fun y => Φ (x,y))) :
    Integrable (fun x => lerayProjectivePairing P (fun y => Φ (x,y)) x) μ ∧
      (∫ x, lerayProjectivePairing P (fun y => Φ (x,y)) x ∂μ) =
      ∫ q, Φ q ∂(Measure.map (fun x : cubic => (x,x)) μ) := by
  let : CompactSpace cubic := isCompact_iff_compactSpace.mp Infinity.cubic_compact
  have hd : Continuous (fun x : cubic => (x,x)) := continuous_id.prodMk continuous_id
  have hc : HasCompactSupport (fun x : cubic => Φ (x,x)) := (isClosed_tsupport _).isCompact
  have he : (fun x : cubic => lerayProjectivePairing P (fun y => Φ (x,y)) x) =
      fun x => Φ (x,x) := funext fun x => lerayProjectivePairing_eq P (hs x) x
  rw [he, integral_map hd.measurable.aemeasurable hΦ.aestronglyMeasurable]
  exact ⟨(hΦ.comp hd).integrable_of_hasCompactSupport (μ := μ) hc, rfl⟩

end
end OMA.FermatFourfold.Pham.KoppelmanOff
