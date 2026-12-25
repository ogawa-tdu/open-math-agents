import HSPSmooth
import HSPConstruct
import HSPNormalPrecise
import HSPInverseCut
import HSPCover
import HSPCoverCut

/-! A single normalized atlas with fixed coefficients works for every
line metric and every twist. The analytic estimate subsequently needs
positivity, hence the eventual quantifier in the final two theorems. -/
noncomputable section
namespace OMA.HodgeKodaira.Pairing
open OMA.S_wp_hodge_conjecture OMA.FS OMA.FS.Projector OMA.HodgeLefschetz
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace ContDiff
variable {n d : ℕ} {Y : Set (HSpace n)} {L B : HolLine Y d} {p : Finset (Patch L)}

open LocalEnergy

theorem comparison_atlas (hs : SmoothProj n d Y) (L : HolLine Y d) :
    ∃ (p : Finset (Patch L)) (T : L2Atlas p) (C : ∀ i : ↥p, Chart i.val)
      (c : ∀ i : ↥p, Coefficients T.w i),
      (∀ i : ↥p, Centered i.val) ∧ (∀ i, Realizes (c i) C) ∧
      ∀ (M : HermMetric L) (q : ℕ), T.SmoothComparison hs M c q := by
  obtain ⟨ε,hε,small⟩ := inverse_cut d
  obtain ⟨p,T,C,hcen,hnear⟩ := precise_atlas hs L hε
  obtain ⟨S,hc,ha,hcov⟩ := compact_cover T.w C
  obtain ⟨D,_,bound⟩ := capture_threshold T.w C S hc ha hcov hs
  obtain ⟨χ,hχ⟩ := choose_cutoffs T.w S hc ha D
  have make (i : ↥p) : ∃ c : Coefficients T.w i, c.χ = χ i ∧ Realizes c C := by
    obtain ⟨hsm,hsupp,hsub,_⟩ := hχ i
    obtain ⟨A,K,sm,hA,lip,hinv⟩ := small T.w C i (tsupport (χ i)) hsupp.isCompact hsub
      (fun x hx => (hnear i x hx).2)
    exact realize T.w C i hsm hsupp hsub A K sm hA lip hinv
  choose c eq hreal using make
  have lower (i : ↥p) (x) (hx : x ∈ S i) : D ≤ (c i).χ x := by
    rw [eq i]
    exact (hχ i).2.2.2 x hx
  refine ⟨p,T,C,c,hcen,hreal,?_⟩
  intro M q
  refine ⟨fun i _ hp => smooth_pairing_twist (c i) C hs (hreal i) M q hp,?_⟩
  exact bound c lower (twistFrames hs L q) (M.twist (fsMetric hs) q)

theorem smooth_pairing_all (hs : SmoothProj n d Y) (L : HolLine Y d) :
    ∃ (p : Finset (Patch L)) (T : L2Atlas p) (c : ∀ i : ↥p, Coefficients T.w i),
      (∀ i : ↥p, Centered i.val) ∧
      ∀ (M : HermMetric L) (q : ℕ) (i : ↥p) (φ : HChartSpace d → ℝ),
        Potential hs M q i.val φ →
          (c i).SmoothPairing (twistFrames hs L q) (M.twist (fsMetric hs) q) φ := by
  obtain ⟨p,T,C,c,hcen,_,h⟩ := comparison_atlas hs L
  exact ⟨p,T,c,hcen,fun M q => (h M q).1⟩

theorem rhs_localization (hs : SmoothProj n d Y) (L : HolLine Y d) :
    ∃ (p : Finset (Patch L)) (T : L2Atlas p), ∀ M : HermMetric L,
      ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ q : ℕ in atTop, T.RHSLocalization hs M q K := by
  obtain ⟨p,T,C,c,_,_,h⟩ := comparison_atlas hs L
  exact ⟨p,T,fun M => T.rhs_of_smooth hs M c (Eventually.of_forall (h M))⟩

end OMA.HodgeKodaira.Pairing

namespace OMA.HodgeKodaira
open OMA.S_wp_hodge_conjecture OMA.FS OMA.FS.Projector Filter
variable {n d : ℕ} {Y : Set (HSpace n)}

/-- On a smooth projective subvariety, any holomorphic line bundle
twisted by a sufficiently high power of the standard bundle is generated
by finitely many holomorphic sections. -/
theorem kodaira_global_generation (hs : SmoothProj n d Y) (L : HolLine Y d) :
    ∃ k : ℕ, ∀ q : ℕ, k ≤ q → Generated (twist L (standard hs) q) := by
  obtain ⟨p,T,h⟩ := Pairing.rhs_localization hs L
  obtain ⟨M⟩ := metric_exists hs L
  obtain ⟨K,_,hk⟩ := h M
  exact T.generated_of_rhs hs M (C := K) hk

end OMA.HodgeKodaira
