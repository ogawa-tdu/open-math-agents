import HRSSheets

/-! Symmetric functions are bounded on the compact product. The analytic
extension gives a single polynomial for each linear functional, independently
of how the sheets are numbered. -/
noncomputable section
namespace OMA.HodgeStein
open OMA.HodgeLelong
open OMA.S_wp_hodge_conjecture OMA.HodgeLefschetz OMA.HodgeKodaira OMA.HodgePD
open OMA.HodgeFiniteness OMA.HodgeRank OMA.HodgeBlocks OMA.HodgeFourReduction OMA.HodgeFourCycles
open OMA.HodgeCut OMA.FS OMA.FS.Projector OMA.HodgeWeak OMA.HodgeStrict OMA.HodgeLocal
open OMA.PeriodReduction
open Set Filter
open scoped Topology
variable {n d : ℕ} {Y : Set (HSpace n)} {L : HolLine Y d} {a b : Co n 2}


variable {U G : Set Base} {K : Set (HomVec n)} {P : HomVec n →L[ℂ] Base} {k : ℕ}

/-- All regular fibers have been enumerated, in arbitrary order. -/
def Lists (K : Set (HomVec n)) (P : HomVec n →L[ℂ] Base) (V : Set Base)
    (f : Base → Fin k → HomVec n) : Prop :=
  ∀ b ∈ V, Function.Injective (f b) ∧ K ∩ P ⁻¹' {b} = range (f b)

theorem exists_lists {V : Set Base} (h : ∀ b ∈ V, Sheets K P b k) :
    ∃ f : Base → Fin k → HomVec n, Lists K P V f := by
  classical
  have a (b : Base) : ∃ g : Fin k → HomVec n,
      b ∈ V → Function.Injective g ∧ K ∩ P ⁻¹' {b} = range g := by
    by_cases hb : b ∈ V
    · obtain ⟨g,_,eg⟩ := h b hb
      exact ⟨fun i => g i b,fun _ => eg.self_of_nhds⟩
    exact ⟨0,fun e => (hb e).elim⟩
  exact Classical.axiomOfChoice a

variable {f : Base → Fin k → HomVec n}

theorem Lists.mem {V : Set Base} (hf : Lists K P V f) {b : Base} (hb : b ∈ V) (i) :
    f b i ∈ K ∧ P (f b i) = b := by
  change f b i ∈ K ∩ P ⁻¹' {b}
  rw [(hf b hb).2]
  exact mem_range_self _

theorem extended_coeff (ext : ExtendsBounded U G) (op : IsOpen (U ∩ G))
    (hk : IsCompact K) (sh : ∀ b ∈ U ∩ G, Sheets K P b k)
    (hf : Lists K P (U ∩ G) f) (L : HomVec n →L[ℂ] ℂ) :
    ∃ a : Fin (Fintype.card (Fin k)+1) → Base → ℂ,
      (∀ i, ∀ b ∈ U, AnalyticAt ℂ (a i) b) ∧
      ∀ b ∈ U ∩ G, ∀ t : ℂ, (∑ i, a i b * t^i.val) = ∏ j, (t - L (f b j)) := by
  let F : Fin k → Base → ℂ := fun j y => L (f y j)
  have hol i (b) (hb : b ∈ U ∩ G) : AnalyticAt ℂ (branchCoefficient F i) b := by
    obtain ⟨g,hg,eg⟩ := sh b hb
    refine branchCoefficient_analytic F (g := fun j => L ∘ g j)
      (fun j => (L.analyticAt _).comp (hg j)) ?_ i
    filter_upwards [op.mem_nhds hb,eg] with y hy ey
    obtain ⟨e,he⟩ := reindex (hf y hy).1 ey.1 ((hf y hy).2.symm.trans ey.2)
    exact ⟨e,fun j => congrArg L (he j)⟩
  have bd i : ∃ M : ℝ, ∀ b ∈ U ∩ G, ‖branchCoefficient F i b‖ ≤ M := by
    let T : Fin k → (Fin k → HomVec n) → ℂ := fun j v => L (v j)
    have cont : Continuous (branchCoefficient T i) := by
      apply continuous_iff_continuousAt.mpr
      intro v
      have H (j : Fin k) : AnalyticAt ℂ (T j) v :=
        (L.comp (ContinuousLinearMap.proj j : (Fin k → HomVec n) →L[ℂ] HomVec n)).analyticAt v
      exact (branch_coeff T H Finset.univ i.val).continuousAt
    have cp : IsCompact {v : Fin k → HomVec n | ∀ j, v j ∈ K} :=
      isCompact_pi_infinite fun _ => hk
    obtain ⟨M,hM⟩ := cp.exists_bound_of_continuousOn cont.continuousOn
    exact ⟨M,fun _ hb => hM _ (fun j => (hf.mem hb j).1)⟩
  choose a ha he using fun i => ext (branchCoefficient F i) (hol i) (bd i)
  refine ⟨a,ha,fun b hb t => ?_⟩
  simp only [fun i => he i hb]
  exact branchCoefficient_eval F b t

end OMA.HodgeStein
