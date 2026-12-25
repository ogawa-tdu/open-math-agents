import HSPBase
noncomputable section
namespace OMA.HodgeKodaira.Pairing
open OMA.S_wp_hodge_conjecture OMA.FS OMA.FS.Projector OMA.HodgeLefschetz OMA.HodgeFiniteness
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace ContDiff
variable {n d : ℕ} {Y : Set (HSpace n)} {L B : HolLine Y d} {p : Finset (Patch L)}
variable (P : WeightedCover p) (C : ∀ i : ↥p, Chart i.val) (i j : ↥p)

open scoped Manifold
include C in
theorem compact_cover :
    ∃ S : ↥p → Set (HChartSpace d), (∀ i, IsCompact (S i)) ∧ (∀ i, S i ⊆ Active P i) ∧
      ∀ x ∈ Y, ∃ i, x ∈ i.val.point '' S i := by
  let N : ℝ := (Fintype.card ↥p : ℝ) + 1
  have pos (a : ℝ) (h : 1 ≤ N * a) : 0 < a := by
    by_contra! hn
    exact not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (by unfold N; positivity) hn)
      (zero_lt_one.trans_le h)
  let S := fun i : ↥p => i.val.K ∩ {x | 1 ≤ N * P.ρ i (i.val.point x)}
  refine ⟨S,?_,?_,?_⟩
  · intro i
    apply i.val.compact.of_isClosed_subset _ inter_subset_left
    apply isOpen_compl_iff.mp
    rw [isOpen_iff_mem_nhds]
    intro x hx
    by_cases hm : x ∈ i.val.K
    · have cont := i.val.continuous.continuousAt (i.val.hg.1.mem_nhds (i.val.sub hm))
      have cf : ContinuousAt (fun y => N * P.ρ i (i.val.point y)) x :=
        continuousAt_const.mul ((P.smooth i 0).continuous.continuousAt.comp cont)
      have e : N * P.ρ i (i.val.point x) < 1 := lt_of_not_ge fun h => hx ⟨hm,h⟩
      exact (cf.eventually (gt_mem_nhds e)).mono fun _ hy h => not_le.mpr hy h.2
    · exact (i.val.compact.isClosed.isOpen_compl.eventually_mem (show x ∈ i.val.Kᶜ from hm)).mono
        fun _ hy h => hy h.1
  · intro i x hx
    have a := pos (P.ρ i (i.val.point x)) hx.2
    have b := i.val.belongs (i.val.sub hx.1)
    have w := P.supp i ⟨b,subset_closure (show i.val.point x ∈ Function.support (P.ρ i) from a.ne')⟩
    obtain ⟨h₁,h₂⟩ := (C i).right _ ⟨b,w⟩
    rw [(C i).inj (interior_subset h₁) hx.1 h₂] at h₁
    exact ⟨h₁,a⟩
  · intro x hx
    have e : ∃ i, 1 ≤ N * P.ρ i x := by
      by_contra! h
      have le := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (h i).le)
      rw [← Finset.mul_sum,P.total x hx,mul_one,Finset.sum_const,Finset.card_univ,
        nsmul_eq_mul,mul_one] at le
      unfold N at le
      linarith
    obtain ⟨i,hi⟩ := e
    have w := P.supp i ⟨hx,subset_closure (show x ∈ Function.support (P.ρ i) from (pos _ hi).ne')⟩
    obtain ⟨h₁,h₂⟩ := (C i).right _ ⟨hx,w⟩
    exact ⟨i,(C i).inv x,⟨interior_subset h₁,show 1 ≤ N * P.ρ i (i.val.point ((C i).inv x)) from
      by rwa [h₂]⟩,h₂⟩

theorem choose_cutoffs (S : ↥p → Set (HChartSpace d))
    (hc : ∀ i, IsCompact (S i)) (ha : ∀ i, S i ⊆ Active P i) (D : ℝ) :
    ∃ χ : ↥p → HChartSpace d → ℝ, ∀ i, ContDiff ℝ ∞ (χ i) ∧ HasCompactSupport (χ i) ∧
      tsupport (χ i) ⊆ Active P i ∧ ∀ x ∈ S i, D ≤ χ i x := by
  apply Classical.axiomOfChoice (β := fun _ : ↥p => HChartSpace d → ℝ)
    (r := fun i f => ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      tsupport f ⊆ Active P i ∧ ∀ x ∈ S i, D ≤ f x)
  intro i
  obtain ⟨T,hT,hi,ht⟩ := exists_compact_between (hc i) (active_open P i) (ha i)
  obtain ⟨b,h₀,h₁,_⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
    (𝓘(ℝ,HChartSpace d)) (n := ⊤) isOpen_interior.isClosed_compl (hc i).isClosed
    (Set.disjoint_left.mpr (fun _ hx hy => hx (hi hy)))
  let f := fun x => D * b x
  have e : tsupport f ⊆ T := by
    intro x hx
    by_contra hn
    have z : f =ᶠ[𝓝 x] 0 := by
      filter_upwards [h₀.filter_mono (nhds_le_nhdsSet (show x ∈ (interior T)ᶜ from
        fun h => hn (interior_subset h)))] with y hy
      simp [f,hy]
    exact (notMem_tsupport_iff_eventuallyEq.mpr z) hx
  refine ⟨f,contDiff_const.mul b.contMDiff.contDiff,
    hT.of_isClosed_subset (isClosed_tsupport f) e, e.trans ht,?_⟩
  intro x hx
  have z : b x = 1 := (h₁.filter_mono (nhds_le_nhdsSet hx)).self_of_nhds
  simp [f,z]

end OMA.HodgeKodaira.Pairing
