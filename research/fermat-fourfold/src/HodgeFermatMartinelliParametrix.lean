import HodgeFermatMartinelliGluing
import HodgeFermatMartinelliCutoff

/-! The finite chart formula split by the product rule. One operator tests
the derivative of the input and the remaining term differentiates the
partition. The latter is retained explicitly in the global identity. -/
namespace OMA.FermatFourfold.Pham.Martinelli
open OMA.S_wp_hodge_conjecture ResidueCharts MeasureTheory Set
open scoped Topology ContDiff
noncomputable section

variable (P : ChartPartition fermatChart)

def ChartPartition.chartWeight (i : P.indices) : V → ℂ :=
  chartTest (fermatChart i) (fun q => P.weight i q • (1 : ℂ))

private theorem chartWeight_spec (i : P.indices) :
    ContDiff ℝ 1 (P.chartWeight i) ∧ HasCompactSupport (P.chartWeight i) ∧
      tsupport (P.chartWeight i) ⊆ (fermatChart i).target := by
  let : CompactSpace cubic := isCompact_iff_compactSpace.mp Infinity.cubic_compact
  apply chartTest_spec
  · exact (tsupport_smul_subset_left (fun q : cubic => P.weight i q) (fun _ => (1 : ℂ))).trans
      ((tsupport_comp_subset_preimage (f := Subtype.val) (P.weight i) continuous_subtype_val).trans
        (P.subordinate i))
  · exact (((P.smooth i).of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).comp_contDiffOn
      i.val.symm_smoothOn).smul contDiffOn_const

/-- Apply the singular coefficients to four coordinate functions in one chart. -/
def localKernel (A : ProjectiveChart) (g : Fin 4 → V → ℂ) (x : cubic) : ℂ := by
  classical
  exact if x ∈ (fermatChart A).source then
    -(6 / (Real.pi : ℂ)^4) * ∑ j, ∫ z in (fermatChart A).target,
      coefficient j (z - fermatChart A x) * g j z else 0

def ChartPartition.derivativeTerm (f : cubic → ℂ) (x : cubic) : ℂ :=
  ∑ i : P.indices, localKernel i (fun j z => P.chartWeight i z *
    wirtinger (fun y => f ((fermatChart i).symm y)) z j) x

def ChartPartition.cutoffTerm (f : cubic → ℂ) (x : cubic) : ℂ :=
  ∑ i : P.indices, localKernel i (fun j z => f ((fermatChart i).symm z) *
    wirtinger (P.chartWeight i) z j) x

/-- Scalar parametrix identity on the entire cubic, with its cutoff error. -/
theorem projective_cutoff_identity {f : cubic → ℂ} (hf : ChartwiseC1 f) (x : cubic) :
    P.derivativeTerm f x + P.cutoffTerm f x = f x := by
  classical
  have hterm (i : P.indices) :
      localKernel i (fun j z => P.chartWeight i z *
        wirtinger (fun y => f ((fermatChart i).symm y)) z j) x +
      localKernel i (fun j z => f ((fermatChart i).symm z) *
        wirtinger (P.chartWeight i) z j) x = P.weight i x • f x := by
    by_cases hx : x ∈ (fermatChart i).source
    · obtain ⟨hχ,hc,ht⟩ := chartWeight_spec P i
      simp only [localKernel, if_pos hx, ← mul_add]
      rw [distributional_divergence_cutoff (fermatChart i).open_target hχ hc ht
        (hf i) (fermatChart i x) ((fermatChart i).map_source hx)]
      simp [ChartPartition.chartWeight, chartTest, (fermatChart i).map_source hx,
        (fermatChart i).left_inv hx, Complex.real_smul]
    · have hn : x.val ∉ tsupport (P.weight i) := fun h => hx (P.subordinate i h)
      simp [localKernel, hx, image_eq_zero_of_notMem_tsupport hn]
  simp only [ChartPartition.derivativeTerm, ChartPartition.cutoffTerm, ← Finset.sum_add_distrib,
    hterm, ← Finset.sum_smul, P.sum_one, one_smul]

/-- On the constant test the entire value is carried by the cutoff term. -/
theorem projective_cutoff_one (x : cubic) : P.cutoffTerm (fun _ => 1) x = 1 := by
  have h := projective_cutoff_identity P (f := fun _ => 1) (fun _ => contDiffOn_const) x
  simpa [ChartPartition.derivativeTerm, localKernel, wirtinger] using h

end
end OMA.FermatFourfold.Pham.Martinelli
