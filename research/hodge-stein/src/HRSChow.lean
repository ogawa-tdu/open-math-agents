import HRSCone
import HRSManifold
import HRSEquations

/-! Extension at the vertex for the scalar-invariant case in all positive
dimensions. The cone criterion is the port of OpenAI/math's smooth Chow
argument. The projective statement uses the original projector coordinates. -/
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

open OAI.NumberTheory.Transcendence.Analytic.Chow
variable {e : ℕ} {C : Set (HomVec n)}

theorem smooth_cone (hc : IsClosed C) (h : SmoothAway C e) (st : DilationStable C) :
    Cone (C \ {0}) := by
  obtain ⟨hm,hi⟩ := punctured_manifold h
  exact ⟨hm,hi,fun x => x.property.2,fun x a ha =>
    ⟨st x.val x.property.1 a ha,smul_ne_zero ha (show x.val ≠ 0 from x.property.2)⟩,
    compact_link hc st⟩

/-- The isolated-point conclusion with dilation invariance. -/
theorem isolated_conical (hc : IsClosed C) (hz : (0 : HomVec n) ∈ closure (C \ {0}))
    (h : SmoothAway C e) (st : DilationStable C) :
    ∃ (m : ℕ) (f : Fin m → HomVec n → ℂ), (∀ i, AnalyticAt ℂ (f i) 0) ∧
      ∀ᶠ z in 𝓝 0, z ∈ C ↔ ∀ i, f i z = 0 :=
  cone_extension (smooth_cone hc h st) (closure_minimal sdiff_subset hc hz)

/-- For the affine cone we can take global homogeneous equations. -/
theorem projective_equations (hc : IsCompact Y) (ch : Charts Y e) :
    ∀ᶠ d : ℕ in atTop, ∃ (m : ℕ) (P : Fin m → MvPolynomial (Fin (n+1)) ℂ),
      (∀ i, (P i).IsHomogeneous d) ∧
      ∀ z : HomVec n, z ∈ affineCone Y ↔ ∀ i, MvPolynomial.eval z (P i) = 0 :=
  cone_equations (smooth_cone (cone_closed hc) (cone_smooth_away ch) (affine_stable Y))
    (Or.inl rfl)

theorem analytic_vertex (hc : IsCompact Y) (ch : Charts Y e) : AnalyticCone Y :=
  cone_extension (smooth_cone (cone_closed hc) (cone_smooth_away ch) (affine_stable Y))
    (Or.inl rfl)

theorem smooth_chow (hc : IsCompact Y) (ch : Charts Y e) : ProjAlg n Y :=
  (analytic_vertex hc ch).projective (chart_points ch)

theorem coneExtension (X : Set (HSpace n)) : ConeExtension X :=
  fun _ _ hc _ ch => analytic_vertex hc ch

theorem surfaceChow (X : Set (HSpace n)) : SurfaceChow X := (coneExtension X).chow

theorem divisor11 (hs : SmoothProj n 3 Y) : Divisor11 hs :=
  divisor11_of_cone hs (coneExtension Y)

theorem middle (hs : SmoothProj n 4 Y) : AtDegree Y 4 2 ↔ Primitive22 hs :=
  middle_of_cone hs (coneExtension Y)

end OMA.HodgeStein
