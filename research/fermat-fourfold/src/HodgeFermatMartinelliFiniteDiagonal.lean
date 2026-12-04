import HodgeFermatMartinelliChartTest
import HodgeFermatMartinelliPartition

/-! A finite sum of coordinate Bochner–Martinelli pairings on the compact cubic.
The partition multiplies the test in the integration variable before differentiating. -/
namespace OMA.FermatFourfold.Pham.Martinelli
open OMA.S_wp_hodge_conjecture Set MeasureTheory
open scoped Topology ContDiff
noncomputable section

variable {ι : Type*} (e : ι → OpenPartialHomeomorph cubic V)

structure ChartPartition where
  indices : Finset ι
  weight : indices → HSpace 5 → ℝ
  smooth : ∀ i, ContDiff ℝ ∞ (weight i)
  nonneg : ∀ i x, 0 ≤ weight i x
  subordinate : ∀ i : indices, ((↑) : cubic → HSpace 5) ⁻¹' tsupport (weight i) ⊆ (e i).source
  sum_one : ∀ x : cubic, ∑ i, weight i x = 1

theorem chartPartition_exists (hc : ∀ x : cubic, ∃ i, x ∈ (e i).source) :
    Nonempty (ChartPartition e) := by
  obtain ⟨s,ρ,hsm,hn,hsub,hsum⟩ := exists_finite_chart_partition
    (fun i => (e i).source) (fun i => (e i).open_source) hc
  exact ⟨⟨s, ρ, hsm, hn, hsub, hsum⟩⟩

variable {e}

def ChartPartition.pairing (P : ChartPartition e) (f : cubic → ℂ) (x : cubic) : ℂ :=
  ∑ i : P.indices, chartPairing (e i) (fun q => P.weight i q • f q) x

theorem ChartPartition.pairing_eq (P : ChartPartition e)
    (he : ∀ i, ContDiffOn ℝ 1 (fun y => ((e i).symm y : HSpace 5)) (e i).target)
    {f : cubic → ℂ}
    (hf : ∀ i : P.indices, ContDiffOn ℝ 1 (fun y => f ((e i).symm y)) (e i).target)
    (x : cubic) : P.pairing f x = f x := by
  let : CompactSpace cubic := isCompact_iff_compactSpace.mp Infinity.cubic_compact
  have hterm (i : P.indices) :
      chartPairing (e i) (fun q => P.weight i q • f q) x = P.weight i x • f x := by
    apply chartPairing_eq
    · exact (tsupport_smul_subset_left (fun q : cubic => P.weight i q) f).trans
        ((tsupport_comp_subset_preimage (f := Subtype.val) (P.weight i) continuous_subtype_val).trans
          (P.subordinate i))
    · exact (((P.smooth i).of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).comp_contDiffOn
        (he i)).smul (hf i)
  simp only [ChartPartition.pairing, hterm, ← Finset.sum_smul, P.sum_one, one_smul]

/-- The glued integral is an actual Bochner integral for every finite center measure. -/
theorem ChartPartition.integrable_pairing (P : ChartPartition e)
    (he : ∀ i, ContDiffOn ℝ 1 (fun y => ((e i).symm y : HSpace 5)) (e i).target)
    (μ : Measure cubic) [IsFiniteMeasure μ] {Φ : cubic × cubic → ℂ} (hΦ : Continuous Φ)
    (hs : ∀ (x : cubic) (i : P.indices),
      ContDiffOn ℝ 1 (fun y => Φ (x, (e i).symm y)) (e i).target) :
    Integrable (fun x => P.pairing (fun y => Φ (x,y)) x) μ := by
  let : CompactSpace cubic := isCompact_iff_compactSpace.mp Infinity.cubic_compact
  have hdiag : Continuous (fun x : cubic => Φ (x,x)) :=
    hΦ.comp (continuous_id.prodMk continuous_id)
  have hc : HasCompactSupport (fun x : cubic => Φ (x,x)) := (isClosed_tsupport _).isCompact
  exact (hdiag.integrable_of_hasCompactSupport (μ := μ) hc).congr
    (.of_forall fun x => (P.pairing_eq he (f := fun y => Φ (x,y)) (hs x) x).symm)

/-- For a continuous test of two points, integrating the glued local pairings in
the center gives precisely the pushforward of the center measure by the diagonal. -/
theorem ChartPartition.integral_eq_diagonal (P : ChartPartition e)
    (he : ∀ i, ContDiffOn ℝ 1 (fun y => ((e i).symm y : HSpace 5)) (e i).target)
    (μ : Measure cubic) {Φ : cubic × cubic → ℂ} (hΦ : Continuous Φ)
    (hs : ∀ (x : cubic) (i : P.indices),
      ContDiffOn ℝ 1 (fun y => Φ (x, (e i).symm y)) (e i).target) :
    (∫ x, P.pairing (fun y => Φ (x,y)) x ∂μ) =
      ∫ q, Φ q ∂(Measure.map (fun x : cubic => (x,x)) μ) := by
  have hd : Continuous (fun x : cubic => (x,x)) := continuous_id.prodMk continuous_id
  rw [integral_map hd.measurable.aemeasurable hΦ.aestronglyMeasurable]
  exact integral_congr_ae (.of_forall fun x => P.pairing_eq he (hs x) x)

end
end OMA.FermatFourfold.Pham.Martinelli
