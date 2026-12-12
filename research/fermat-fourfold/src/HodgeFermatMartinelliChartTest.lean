import HodgeFermatMartinelliLocalDiagonal

/-! The chart contribution of a compactly supported scalar test. The
integral uses Lebesgue volume in the chosen four complex coordinates. -/
namespace OMA.FermatFourfold.Pham.Martinelli
open MeasureTheory Set
open scoped Topology
noncomputable section
variable {X : Type*} [TopologicalSpace X]

def chartTest (e : OpenPartialHomeomorph X V) (f : X → ℂ) : V → ℂ :=
  e.target.indicator (fun y => f (e.symm y))

theorem chartTest_spec [CompactSpace X] (e : OpenPartialHomeomorph X V) {f : X → ℂ}
    (hs : tsupport f ⊆ e.source) (hf : ContDiffOn ℝ 1 (fun y => f (e.symm y)) e.target) :
    ContDiff ℝ 1 (chartTest e f) ∧ HasCompactSupport (chartTest e f) ∧
      tsupport (chartTest e f) ⊆ e.target := by
  let K := e '' tsupport f
  have hK : IsCompact K := (isClosed_tsupport f).isCompact.image_of_continuousOn
    (e.continuousOn.mono hs)
  have hKU : K ⊆ e.target := image_subset_iff.mpr fun x hx => e.map_source (hs hx)
  have hv (y : V) (hy : y ∈ e.target) (hout : y ∉ K) : f (e.symm y) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    exact fun hx => hout ⟨_, hx, e.right_inv hy⟩
  obtain ⟨h₁,h₂,h₃⟩ := chartTest_zeroExtension e.open_target hK hKU hf hv
  exact ⟨h₁,h₂,h₃.trans hKU⟩

/-- A source point outside this chart contributes zero. -/
def chartPairing (e : OpenPartialHomeomorph X V) (f : X → ℂ) (x : X) : ℂ := by
  classical
  exact if x ∈ e.source then -(6 / (Real.pi : ℂ)^4) * ∑ j,
    ∫ z in e.target, coefficient j (z - e x) * wirtinger (chartTest e f) z j else 0

theorem chartPairing_eq [CompactSpace X] (e : OpenPartialHomeomorph X V) {f : X → ℂ}
    (hs : tsupport f ⊆ e.source) (hf : ContDiffOn ℝ 1 (fun y => f (e.symm y)) e.target)
    (x : X) : chartPairing e f x = f x := by
  classical
  by_cases hx : x ∈ e.source
  · obtain ⟨h₁,h₂,h₃⟩ := chartTest_spec e hs hf
    rw [chartPairing, if_pos hx, distributional_divergence_on e.target (e x) h₁ h₂ h₃]
    simp only [chartTest, indicator_of_mem (e.map_source hx), e.left_inv hx]
  · rw [chartPairing, if_neg hx, image_eq_zero_of_notMem_tsupport (fun h => hx (hs h))]

/-- Both actual integrals give the same signed unit mass for a test supported
on the overlap, without identifying the two kernels away from the center. -/
theorem chartPairing_overlap [CompactSpace X] (e d : OpenPartialHomeomorph X V) {f : X → ℂ}
    (hs : tsupport f ⊆ e.source ∩ d.source)
    (he : ContDiffOn ℝ 1 (fun y => f (e.symm y)) e.target)
    (hd : ContDiffOn ℝ 1 (fun y => f (d.symm y)) d.target) (x : X) :
    chartPairing e f x = chartPairing d f x := by
  rw [chartPairing_eq e (hs.trans inter_subset_left) he,
      chartPairing_eq d (hs.trans inter_subset_right) hd]

end
end OMA.FermatFourfold.Pham.Martinelli
