import HPLVertex

/-! An isolated-point extension problem stated without reference to
projective varieties, line bundles, algebraic sets or homology. -/
noncomputable section
namespace OMA.HodgeLelong
open OMA.S_wp_hodge_conjecture OMA.HodgeLefschetz OMA.HodgeKodaira OMA.HodgePD
open OMA.HodgeFiniteness OMA.HodgeRank OMA.HodgeBlocks OMA.HodgeFourReduction OMA.HodgeFourCycles
open OMA.HodgeCut OMA.FS OMA.FS.Projector OMA.HodgeWeak OMA.HodgeStrict OMA.HodgeLocal
open OMA.PeriodReduction
open Set Filter
open scoped Topology
variable {n d : ℕ} {Y : Set (HSpace n)} {L : HolLine Y d} {a b : Co n 2}

def affineCone (Y : Set (HSpace n)) : Set (HomVec n) :=
  {z | z = 0 ∨ projPt z ∈ Y}

theorem cone_closed (h : IsCompact Y) : IsClosed (affineCone Y) := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  have hn : z ≠ 0 := fun e => hz (Or.inl e)
  have hy : projPt z ∈ Yᶜ := fun e => hz (Or.inr e)
  have c := (proj_smoothAt 1 hn).continuousAt
  filter_upwards [isOpen_ne.mem_nhds hn,c.eventually (h.isClosed.isOpen_compl.mem_nhds hy)]
    with w hw hw' using fun h' => h'.elim hw hw'

theorem cone_accumulation {e : ℕ} (ch : Charts Y e) (hne : Y.Nonempty) :
    (0 : HomVec n) ∈ closure (affineCone Y \ {0}) := by
  obtain ⟨x,hx⟩ := hne
  obtain ⟨z,hz,rfl⟩ := chart_points ch x hx
  have ray : Tendsto (fun r : ℂ => r • z) (𝓝[≠] 0) (𝓝 0) := by
    apply Tendsto.mono_left _ nhdsWithin_le_nhds
    simpa using (show Continuous (fun r : ℂ => r • z) by fun_prop).tendsto 0
  apply mem_closure_of_tendsto ray
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact ⟨Or.inr (by rwa [OMA.ProjectorCells.projector_scale r hr]),smul_ne_zero hr hz⟩

def SmoothAway (C : Set (HomVec n)) (e : ℕ) : Prop :=
  ∀ z ∈ C, z ≠ 0 →
    ∃ (V : Set (ℂ × HChartSpace e)) (W : Set (HomVec n))
      (f : ℂ × HChartSpace e → HomVec n) (r : HomVec n → ℂ × HChartSpace e),
      IsOpen V ∧ IsOpen W ∧ z ∈ W ∧ (0 : HomVec n) ∉ W ∧
      DifferentiableOn ℂ f V ∧ (∀ t ∈ V, Function.Injective (fderiv ℂ f t)) ∧
      f '' V = C ∩ W ∧ ContinuousOn r (C ∩ W) ∧ LeftInvOn r f V

/-- The case of a smooth complex threefold off an isolated point. This
is a proposition used as a premise, not an asserted extension theorem. -/
def IsolatedExtension (n : ℕ) : Prop :=
  ∀ C : Set (HomVec n), IsClosed C → (0 : HomVec n) ∈ closure (C \ {0}) →
    SmoothAway C 2 →
    ∃ (m : ℕ) (f : Fin m → HomVec n → ℂ), (∀ i, AnalyticAt ℂ (f i) 0) ∧
      ∀ᶠ z in 𝓝 0, z ∈ C ↔ ∀ i, f i z = 0


end OMA.HodgeLelong
