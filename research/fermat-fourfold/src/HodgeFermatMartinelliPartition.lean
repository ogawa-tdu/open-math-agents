import HodgeFermatInfinityFibres
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! Smooth ambient partitions on a finite subcover of relatively open subsets
of the compact projective Fermat cubic in its projector embedding. -/
namespace OMA.FermatFourfold.Pham.Martinelli
open OMA.S_wp_hodge_conjecture Set
open scoped Topology Manifold ContDiff
noncomputable section

theorem exists_finite_chart_partition {ι : Type*} (U : ι → Set cubic)
    (ho : ∀ i, IsOpen (U i)) (hcover : ∀ x : cubic, ∃ i, x ∈ U i) :
    ∃ (s : Finset ι) (ρ : s → HSpace 5 → ℝ),
      (∀ i, ContDiff ℝ ∞ (ρ i)) ∧ (∀ i x, 0 ≤ ρ i x) ∧
      (∀ i : s, ((↑) : cubic → HSpace 5) ⁻¹' tsupport (ρ i) ⊆ U i) ∧
      ∀ x : cubic, ∑ i, ρ i x = 1 := by
  classical
  have hopen (i : ι) : ∃ O : Set (HSpace 5), IsOpen O ∧ Subtype.val ⁻¹' O = U i :=
    isOpen_induced_iff.mp (ho i)
  choose O hO htrace using hopen
  have hcov : cubic ⊆ ⋃ i, O i := by
    intro x hx
    obtain ⟨i, hi⟩ := hcover ⟨x,hx⟩
    rw [← htrace i] at hi
    exact mem_iUnion.mpr ⟨i, hi⟩
  obtain ⟨s, hs⟩ := Infinity.cubic_compact.elim_finite_subcover O hO hcov
  have hfin : cubic ⊆ ⋃ i : s, O i := by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hs hx)
    exact mem_iUnion.mpr ⟨⟨i, hi⟩, hxi⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓘(ℝ,HSpace 5))
    Infinity.cubic_compact.isClosed (fun i : s => O i) (fun i => hO i) hfin
  refine ⟨s, fun i x => ρ i x, fun i => (ρ i).contMDiff.contDiff,
    fun i x => ρ.nonneg i x, ?_, ?_⟩
  · intro i x hx
    rw [← htrace]
    exact hρ i hx
  · intro x
    simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one x.property

end
end OMA.FermatFourfold.Pham.Martinelli
