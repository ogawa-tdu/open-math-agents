import HSPChange
noncomputable section
namespace OMA.HodgeKodaira.Pairing
open OMA.S_wp_hodge_conjecture OMA.FS OMA.FS.Projector OMA.HodgeLefschetz OMA.HodgeFiniteness
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace ContDiff
variable {n d : ℕ} {Y : Set (HSpace n)} {L B : HolLine Y d} {p : Finset (Patch L)}
variable (P : WeightedCover p) (C : ∀ i : ↥p, Chart i.val) (i j : ↥p)
open LocalEnergy
variable (S : ↥p → Set (HChartSpace d))

def region : Set (HChartSpace d) := S i ∩ i.val.point ⁻¹' tsupport (P.ρ j)
def moved : Set (HChartSpace d) := coord C i j '' region P i j S

variable (hc : ∀ i, IsCompact (S i)) (ha : ∀ i, S i ⊆ Active P i)

include ha in
theorem region_domain : region P i j S ⊆ domain i j := by
  intro x hx
  have hm := ha i hx.1
  exact ⟨hm.1,P.supp j ⟨i.val.belongs (i.val.sub (interior_subset hm.1)),hx.2⟩⟩

include hc ha in
theorem region_compact : IsCompact (region P i j S) := by
  apply (hc i).of_isClosed_subset _ inter_subset_left
  apply isOpen_compl_iff.mp
  rw [isOpen_iff_mem_nhds]
  intro x hx
  by_cases hm : x ∈ S i
  · have cont := i.val.continuous.continuousAt (i.val.hg.1.mem_nhds
      (i.val.sub (interior_subset (ha i hm).1)))
    have mn : i.val.point x ∈ (tsupport (P.ρ j))ᶜ := fun h => hx ⟨hm,h⟩
    exact (cont.eventually ((isClosed_tsupport _).isOpen_compl.eventually_mem mn)).mono
      fun _ hy h => hy h.2
  · exact ((hc i).isClosed.isOpen_compl.eventually_mem (show x ∈ (S i)ᶜ from hm)).mono fun _ hy h => hy h.1

include ha in
theorem moved_sub : moved P C i j S ⊆ j.val.K := by
  rintro _ ⟨x,hx,rfl⟩
  exact interior_subset (transport_mem C i j (region_domain P i j S ha hx)).1

include hc ha in
theorem moved_compact : IsCompact (moved P C i j S) :=
  (region_compact P i j S hc ha).image_of_continuousOn fun _ hx =>
    (coord_differentiable C i j (region_domain P i j S ha hx)).continuousAt.continuousWithinAt

include hc ha in
theorem weighted_union
    (cover : ∀ x ∈ Y, ∃ i, x ∈ i.val.point '' S i)
    (f : HChartSpace d → ℝ) (hf : IntegrableOn f j.val.K)
    (hn : ∀ y ∈ j.val.K, 0 ≤ f y) (hz : ∀ y ∈ j.val.K, P.ρ j (j.val.point y) = 0 → f y = 0) :
    (∫ y in j.val.K, f y) ≤ ∑ i : ↥p, ∫ y in moved P C i j S, f y := by
  let h := fun i => (moved P C i j S).indicator f
  have hi (i) : Integrable (h i) :=
    (integrable_indicator_iff (moved_compact P C i j S hc ha).measurableSet).mpr
      (hf.mono_set (moved_sub P C i j S ha))
  have nn (y : HChartSpace d) (i : ↥p) : 0 ≤ h i y := by
    by_cases hy : y ∈ moved P C i j S
    · rw [show h i y = f y from indicator_of_mem hy f]
      exact hn y (moved_sub P C i j S ha hy)
    · exact le_of_eq (indicator_of_notMem hy f).symm
  have hp (y : HChartSpace d) : j.val.K.indicator f y ≤ ∑ i, h i y := by
    by_cases hy : y ∈ j.val.K
    · rw [indicator_of_mem hy]
      by_cases e : P.ρ j (j.val.point y) = 0
      · rw [hz y hy e]
        exact Finset.sum_nonneg fun i _ => nn y i
      obtain ⟨i,x,hx,eq⟩ := cover _ (j.val.belongs (j.val.sub hy))
      have hr : x ∈ region P i j S := by
        refine ⟨hx,show i.val.point x ∈ tsupport (P.ρ j) from ?_⟩
        rw [eq]
        exact subset_closure (show j.val.point y ∈ Function.support (P.ρ j) from e)
      obtain ⟨h₁,h₂⟩ := transport_mem C i j (region_domain P i j S ha hr)
      have hm : y ∈ moved P C i j S :=
        ⟨x,hr,(C j).inj (interior_subset h₁) hy (h₂.trans eq)⟩
      exact (le_of_eq (show h i y = f y from indicator_of_mem hm f).symm).trans
        (Finset.single_le_sum (fun a _ => nn y a) (Finset.mem_univ i))
    · rw [indicator_of_notMem hy]
      exact Finset.sum_nonneg fun i _ => nn y i
  have e := integral_mono ((integrable_indicator_iff j.val.compact.measurableSet).mpr hf)
    (integrable_finsetSum _ fun i _ => hi i) hp
  rw [integral_indicator j.val.compact.measurableSet,integral_finsetSum _ fun i _ => hi i] at e
  exact e.trans_eq (Finset.sum_congr rfl fun i _ =>
    integral_indicator (moved_compact P C i j S hc ha).measurableSet)

end OMA.HodgeKodaira.Pairing
