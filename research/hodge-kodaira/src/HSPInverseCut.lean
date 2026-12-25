import HSPInverseSmall

/-! Local inverse metric defects. A common scalar cutoff preserves the
pointwise Hilbert–Schmidt bound and gives compact support to every entry. -/
noncomputable section
namespace OMA.HodgeKodaira.Pairing
open OMA.S_wp_hodge_conjecture OMA.FS OMA.FS.Projector OMA.HodgeLefschetz OMA.HodgeFiniteness
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace ContDiff Manifold

theorem inverse_cut (d : ℕ) : ∃ ε : ℝ, 0 < ε ∧
    ∀ {n : ℕ} {Y : Set (HSpace n)} {L : HolLine Y d} {p : Finset (Patch L)}
      (P : WeightedCover p) (C : ∀ j : ↥p, Chart j.val) (i : ↥p) (K : Set (HChartSpace d)),
    IsCompact K → K ⊆ Active P i →
    (∀ x ∈ Active P i, ∀ j l, ‖gram P C i x j l - (if j = l then 1 else 0)‖ ≤ ε) →
    ∃ (A : Fields d) (D : ℝ),
      (∀ j l, ∀ m : ℕ, ContDiff ℝ m (A j l)) ∧
      (∀ x, sqMat (fun j l => A j l x) ≤ 1/8) ∧
      (∀ j l x y, ‖A j l x - A j l y‖ ≤ D * dist x y) ∧
      ∀ x ∈ K, ∀ j l, A j l x = (1 - (gramMatrix P C i x)⁻¹) j l := by
  obtain ⟨ε,hε,small⟩ := inverse_small d
  refine ⟨ε,hε,?_⟩
  intro n Y L p P C i K hk ha h
  obtain ⟨T,hT,hi,ht⟩ := exists_compact_between hk (active_open P i) ha
  obtain ⟨b,h₀,h₁,hr⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
    (𝓘(ℝ,HChartSpace d)) (n := ⊤) isOpen_interior.isClosed_compl hk.isClosed
    (Set.disjoint_left.mpr (fun _ hx hy => hx (hi hy)))
  let A : Fields d := fun j l x => (b x : ℂ) * (1 - (gramMatrix P C i x)⁻¹) j l
  have near (j l : Fin d) (u : HChartSpace d) (hu : u ∉ interior T) : A j l =ᶠ[𝓝 u] 0 := by
    filter_upwards [h₀.filter_mono (nhds_le_nhdsSet (show u ∈ (interior T)ᶜ from hu))] with y hy
    simp [A,hy]
  have sm (j l : Fin d) (m : ℕ) : ContDiff ℝ m (A j l) := by
    refine contDiff_iff_contDiffAt.mpr fun u => ?_
    by_cases hu : u ∈ interior T
    · have hb : ContDiff ℝ m b :=
        b.contMDiff.contDiff.of_le (by exact_mod_cast (le_top : (m : ℕ∞) ≤ ⊤))
      exact (Complex.ofRealCLM.contDiff.comp hb).contDiffAt.mul
        (contDiffAt_const.sub (inverse_smooth P C i (ht (interior_subset hu)) j l m))
    · exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq (near j l u hu)
  have compact (j l : Fin d) : HasCompactSupport (A j l) := by
    apply hT.of_isClosed_subset (isClosed_tsupport _)
    intro u hu
    by_contra hn
    exact (notMem_tsupport_iff_eventuallyEq.mpr (near j l u (fun hv => hn (interior_subset hv)))) hu
  choose R hR using fun z : Fin d × Fin d => ContDiff.lipschitzWith_of_hasCompactSupport
    (compact z.1 z.2) (sm z.1 z.2 1) one_ne_zero
  obtain ⟨D,hD⟩ := (finite_range (fun z => (R z : ℝ))).bddAbove
  refine ⟨A,D,sm,?_,?_,?_⟩
  · intro x
    by_cases hx : x ∈ interior T
    · have h' := ht (interior_subset hx)
      refine le_trans ?_ (small (gramMatrix P C i x) (h x h'))
      apply Finset.sum_le_sum
      intro j _
      apply Finset.sum_le_sum
      intro l _
      have bb : ‖(b x : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real,Real.norm_of_nonneg (hr x).1]
        exact (hr x).2
      dsimp only [A]
      rw [norm_mul]
      exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) bb) 2
    · have z (j l) : A j l x = 0 := (near j l x hx).eq_of_nhds
      simp [sqMat,z]
  · intro j l x y
    rw [← dist_eq_norm]
    exact ((hR (j,l)).dist_le_mul x y).trans
      (mul_le_mul_of_nonneg_right (hD (mem_range_self (j,l))) dist_nonneg)
  · intro x hx j l
    have e : b x = 1 := (h₁.filter_mono (nhds_le_nhdsSet hx)).self_of_nhds
    simp [A,e]

end OMA.HodgeKodaira.Pairing
