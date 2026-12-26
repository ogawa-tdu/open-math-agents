import HPLDescent
import HPLReindex
import HPLCut

/-! The algebraicity obligation in the smooth-flag version of the
Lefschetz theorem. All transversality, connectedness, and auxiliary
hyperplane choices are made here. -/
noncomputable section
namespace OMA.HodgeLelong
open OMA.S_wp_hodge_conjecture OMA.HodgeLefschetz OMA.HodgeKodaira OMA.HodgePD
open OMA.HodgeFiniteness OMA.HodgeRank OMA.HodgeBlocks OMA.HodgeFourReduction OMA.HodgeFourCycles
open OMA.HodgeCut OMA.FS OMA.FS.Projector OMA.HodgeWeak OMA.HodgeStrict OMA.HodgeLocal
open OMA.PeriodReduction
open Set Filter
open scoped Topology
variable {n d : ℕ} {Y : Set (HSpace n)} {L : HolLine Y d} {a b : Co n 2}

variable {e : ℕ} {X : Set (HSpace n)}

theorem jet_connected (hs : SmoothProj n d Y) (hd : 2 ≤ d) (gen : JetGenerated L)
    (s : Section L) : IsConnected s.zeros := by
  obtain ⟨m,t,h⟩ := gen.exists_fin
  exact section_connected s hs hd h

def AnalyticDivisor (Y : Set (HSpace n)) (e : ℕ) (p : Dual Y) : Prop :=
  ∃ D : Effective Y (e+1), D.HasClass p ∧ Transverse D.eqn ∧
    IsCompact D.support ∧ IsConnected D.support ∧ Charts D.support e

theorem Movable.divisor (hs : SmoothProj n (e+1) Y) (hd : 1 ≤ e)
    {p : Dual Y} (h : Movable Y (e+1) p) : AnalyticDivisor Y e p := by
  obtain ⟨D,hD,tr,gen,_⟩ := h ∅ countable_empty
  exact ⟨D,hD,tr,zeros_compact hs D.eqn,jet_connected hs (by omega) gen D.eqn,
    transverse_charts hs tr⟩

/-- Lefschetz in the analytic category with smooth connected representatives,
in all complex dimensions at least two. -/
theorem lefschetz_divisors (hs : SmoothProj n (e+1) Y) (hd : 1 ≤ e)
    (p : Dual Y) (hp : rationalReading p ∈ onSpan hs 1) :
    ∃ m : ℕ, 0 < m ∧ ∃ u v : Dual Y,
      AnalyticDivisor Y e u ∧ AnalyticDivisor Y e v ∧ (m : ℚ) • p = u - v := by
  obtain ⟨m,hm,u,v,hu,hv,h⟩ := rational_lefschetz hs p hp
  exact ⟨m,hm,u,v,hu.divisor hs hd,hv.divisor hs hd,h⟩

/-- Only the surface case of Chow inside the given ambient set is used.
The Charts predicate contains no algebraicity or cohomological condition. -/
def SurfaceChow (X : Set (HSpace n)) : Prop :=
  ∀ Z ⊆ X, IsCompact Z → IsConnected Z → Charts Z 2 → ProjAlg n Z

theorem SurfaceChow.mono (h : SurfaceChow X) (sub : Y ⊆ X) : SurfaceChow Y :=
  fun Z hz => h Z (hz.trans sub)

theorem AnalyticDivisor.carried {p : Dual Y} (h : AnalyticDivisor Y 2 p)
    (ch : SurfaceChow Y) : Carried Y p := by
  obtain ⟨D,hD,_,hc,hn,hz⟩ := h
  have sub : D.support ⊆ Y := fun _ he => he.1
  have sm : SmoothProj n 2 D.support := ⟨ch _ sub hc hn hz,hn,hz⟩
  exact ⟨D.support,sub,sm,smooth_hyperplane sm,hD.2⟩

theorem divisor11_of_surface_chow (hs : SmoothProj n 3 Y) (ch : SurfaceChow Y) :
    Divisor11 hs := by
  intro p hp
  obtain ⟨m,hm,u,v,hu,hv,he⟩ := lefschetz_divisors (e := 2) hs (by decide) p hp
  exact flagSpan_of_difference hs (Nat.cast_ne_zero.mpr hm.ne') (hu.carried ch) (hv.carried ch) he

theorem middle_of_surface_chow (hs : SmoothProj n 4 X) (ch : SurfaceChow X) :
    AtDegree X 4 2 ↔ Primitive22 hs := by
  obtain ⟨l,_,hy,_⟩ := smooth_hyperplane_avoid (d := 3) hs (by decide) countable_empty
  exact middle_of_divisor hs hy inter_subset_left l rfl
    (divisor11_of_surface_chow hy (ch.mono inter_subset_left))


end OMA.HodgeLelong
