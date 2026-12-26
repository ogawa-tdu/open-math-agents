import HRSTrace
import HRSJoint

/-! A reduction for general closed sets. Local holomorphic equations
over the punctured bases suffice, including over the critical values
away from zero. No connectedness hypothesis on the punctured set. -/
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

variable {C : Set (HomVec n)} {r : ℝ} {P : HomVec n →L[ℂ] Base}

theorem mass_continuous : Continuous (mass (n := n)) := by unfold mass; fun_prop

theorem trunc_near (hr : 0 < r) : ∀ᶠ z : HomVec n in 𝓝 0, mass z ≤ r :=
  (mass_continuous.continuousAt.eventually
    (ge_mem_nhds (show mass (0 : HomVec n) < r by simpa [mass] using hr)))

theorem trunc_compact (hc : IsClosed C) (r : ℝ) : IsCompact (Trunc C r) := by
  have cl : IsClosed (Trunc C r) := hc.inter (isClosed_le mass_continuous continuous_const)
  refine (isCompact_closedBall (0 : HomVec n) (Real.sqrt r)).of_isClosed_subset cl ?_
  intro z hz
  rw [Metric.mem_closedBall, dist_zero_right]
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i => ?_
  apply Real.le_sqrt_of_sq_le
  rw [← Complex.normSq_eq_norm_sq]
  exact (Finset.single_le_sum (f := fun i => Complex.normSq (z i))
    (fun j _ => Complex.normSq_nonneg _) (Finset.mem_univ i)).trans hz.2

theorem link_separated (hc : IsClosed C) (good : Good C r P) :
    ∀ᶠ b in 𝓝 0, b ∉ P '' Link C r := by
  have hc' : IsCompact (Link C r) := by
    apply (trunc_compact hc r).of_isClosed_subset
      (hc.inter (isClosed_eq mass_continuous continuous_const))
    exact fun _ hz => ⟨hz.1,le_of_eq hz.2⟩
  exact (hc'.image P.continuous).isClosed.isOpen_compl.mem_nhds
    (by rintro ⟨z,hz,e⟩; exact good.avoid z hz e)

theorem equations_dense (good : Good C r P) (hr : 0 < r)
    (pol : FiberPolynomials (Trunc C r) P) :
    ∃ (m : ℕ) (F : Fin m → HomVec n → ℂ), (∀ i, AnalyticAt ℂ (F i) 0) ∧
      ∀ᶠ z in 𝓝 0, (z ∈ C → ∀ i, F i z = 0) ∧
        (P z ≠ 0 → (∀ i, F i z = 0) → z ∈ C) := by
  obtain ⟨m,F,ha,he⟩ := pol.equations
  refine ⟨m,F,ha,?_⟩
  have near : ∀ᶠ z in 𝓝 0, P z ≠ 0 → (z ∈ C ↔ ∀ i, F i z = 0) := by
    filter_upwards [he,trunc_near (n := n) hr] with z hz hm
    exact fun hn => (show z ∈ C ↔ z ∈ Trunc C r from (and_iff_left hm).symm).trans (hz hn)
  have cont (i) : ∀ᶠ z in 𝓝 0, ContinuousAt (F i) z :=
    (ha i).eventually_analyticAt.mono fun _ h => h.continuousAt
  filter_upwards [eventually_eventually_nhds.mpr near,eventually_all.mpr cont] with z hz hcont
  refine ⟨?_,fun hn => (hz.self_of_nhds hn).mpr⟩
  intro hzc i
  by_contra hne
  obtain ⟨y,⟨hy,hny⟩,hyc,hpy⟩ := mem_closure_iff_nhds.mp (good.dense hzc) _
    (inter_mem hz ((hcont i).eventually_ne hne))
  exact hny ((hy hpy).mp hyc i)

/-- The proper-projection input left on the punctured base. -/
def ProjectionPrinciple (n : ℕ) : Prop :=
  ∀ (C : Set (HomVec n)), IsClosed C → SmoothAway C 2 →
    ∀ (r : ℝ), 0 < r → ∀ P : HomVec n →L[ℂ] Base, Good C r P →
    FiberPolynomials (Trunc C r) P

theorem isolated_of_joint (hc : IsClosed C) (hz : (0 : HomVec n) ∈ closure (C \ {0}))
    (hr : 0 < r) {ι : Type} [Fintype ι] (P : ι → HomVec n →L[ℂ] Base)
    (good : ∀ i, Good C r (P i)) (sep : ∀ z, (∀ i, P i z = 0) → z = 0)
    (pol : ∀ i, FiberPolynomials (Trunc C r) (P i)) :
    ∃ (m : ℕ) (F : Fin m → HomVec n → ℂ), (∀ i, AnalyticAt ℂ (F i) 0) ∧
      ∀ᶠ z in 𝓝 0, z ∈ C ↔ ∀ i, F i z = 0 := by
  classical
  choose m F ha he using fun i => equations_dense (good i) hr (pol i)
  let J := Σ i, Fin (m i)
  let e := Fintype.equivFin J
  refine ⟨Fintype.card J,fun k => F (e.symm k).1 (e.symm k).2,
    fun _ => ha _ _,?_⟩
  filter_upwards [eventually_all.mpr he] with z hzz
  refine ⟨fun hzc k => (hzz _).1 hzc _,?_⟩
  intro H
  by_cases h0 : z = 0
  · rw [h0]
    exact closure_minimal sdiff_subset hc hz
  obtain ⟨i,hi⟩ := not_forall.mp (mt (sep z) h0)
  apply (hzz i).2 hi
  intro j
  have H' : ∀ t : J, F t.1 t.2 z = 0 := by
    intro t
    obtain ⟨k,rfl⟩ := e.symm.surjective t
    exact H k
  exact H' ⟨i,j⟩

theorem isolated_of_projection (trace : ProjectionPrinciple n) : IsolatedExtension n := by
  intro C hc hz h
  obtain ⟨r,hr,ι,fi,P,good,sep⟩ := joint_projections hz h
  exact isolated_of_joint hc hz hr P good sep (fun i => trace C hc h r hr _ (good i))

end OMA.HodgeStein
