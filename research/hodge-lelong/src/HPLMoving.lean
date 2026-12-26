import HPLTwist
import HPLStandard
import HPLBertini
import HPLJetAtlas

/-! Moving effective divisors, on the singular cohomology of the given
projective variety. Classes and avoidance are obtained simultaneously. -/
noncomputable section
namespace OMA.HodgeLelong
open OMA.S_wp_hodge_conjecture OMA.HodgeLefschetz OMA.HodgeKodaira OMA.HodgePD
open OMA.HodgeFiniteness OMA.HodgeRank OMA.HodgeBlocks OMA.HodgeFourReduction OMA.HodgeFourCycles
open OMA.HodgeCut OMA.FS OMA.FS.Projector OMA.HodgeWeak OMA.HodgeStrict OMA.HodgeLocal
open OMA.PeriodReduction
open Set Filter
open scoped Topology
variable {n d : ℕ} {Y : Set (HSpace n)} {L : HolLine Y d} {a b : Co n 2}

abbrev Dual (Y : Set (HSpace n)) := Module.Dual ℚ (Ordinary Y 1)

abbrev hDual (hs : SmoothProj n d Y) : Dual Y :=
  uct Y (coClass (a := hyperplane n) (hyperplane_closed hs.1))

/-- Chern class of the equations, together with a singular representative
supported on the zero set. -/
def Effective.HasClass (D : Effective Y d) (p : Dual Y) : Prop :=
  (∀ x, EqClass Y d D.line.U D.eqn.val x ↔ uct Y x = p) ∧
  ∃ (a : Co n 2) (ha : ClosedTwo Y a), uct Y (coClass ha) = p ∧ ExactOff Y D.support a

def JetGenerated (L : HolLine Y d) : Prop :=
  ∃ (m : ℕ) (s : Fin m × Fin (n+1) → Section L), SpansJets s

def Movable (Y : Set (HSpace n)) (d : ℕ) (p : Dual Y) : Prop :=
  ∀ S : Set Y, S.Countable → ∃ D : Effective Y d,
    D.HasClass p ∧ Transverse D.eqn ∧ JetGenerated D.line ∧ ∀ x ∈ S, x.val ∉ D.support

theorem movable_of_jets (hs : SmoothProj n d Y) (ha : ClosedTwo Y a)
    (M : AtlasModel Y d a) (gen : JetGenerated (ofAtlas M)) :
    Movable Y d (uct Y (coClass ha)) := by
  intro S hS
  obtain ⟨m,t,h⟩ := gen
  obtain ⟨s,tr,reg,avoid⟩ := analytic_bertini hs h hS
  exact ⟨⟨ofAtlas M,s,reg⟩,⟨fun x => (atlas_class hs ha M s reg x).trans
    (uct Y).injective.eq_iff.symm, a,ha,rfl,supported_class hs ha M s⟩,tr,⟨m,t,h⟩,avoid⟩

theorem moving_twists (hs : SmoothProj n d Y) (ha : ClosedTwo Y a)
    (M : AtlasModel Y d a) :
    ∃ N : ℕ, ∀ q : ℕ, N ≤ q → Movable Y d (uct Y (coClass ha) + (q : ℚ) • hDual hs) := by
  obtain ⟨H,π,sub,e⟩ := standard_atlas hs
  obtain ⟨N,gen⟩ := jet_twists hs M (H := H) ⟨π,sub,e⟩
  refine ⟨N,fun q hq => ?_⟩
  have h := movable_of_jets hs (closed_twist ha (hyperplane_closed hs.1) q)
    (M.twist H q) (gen q hq)
  rw [uct_add_twist] at h
  exact h

theorem moving_zero (hs : SmoothProj n d Y) :
    ∃ N : ℕ, ∀ q : ℕ, N ≤ q → Movable Y d ((q : ℚ) • hDual hs) := by
  have hz : rationalReading (0 : Dual Y) ∈ onSpan hs 1 := by
    rw [show rationalReading (0 : Dual Y) = 0 by ext; simp [rationalReading_apply]]
    exact (onSpan hs 1).zero_mem
  obtain ⟨m,_,a,ha,_,he,⟨D⟩⟩ := rational_curvature hs 0 hz
  obtain ⟨M⟩ := D.atlas (local_dolbeault hs)
  simpa only [he,smul_zero,zero_add] using moving_twists hs ha M

/-- Two zero divisors suffice. They can avoid different prescribed
countable sets, on disconnected varieties as well. -/
def Difference (Y : Set (HSpace n)) (d : ℕ) (p : Dual Y) : Prop :=
  ∃ u v : Dual Y, Movable Y d u ∧ Movable Y d v ∧ p = u - v

theorem atlas_difference (hs : SmoothProj n d Y) (ha : ClosedTwo Y a)
    (M : AtlasModel Y d a) : Difference Y d (uct Y (coClass ha)) := by
  obtain ⟨N,h⟩ := moving_twists hs ha M
  obtain ⟨K,k⟩ := moving_zero hs
  exact ⟨_,_,h (max N K) (le_max_left _ _),k (max N K) (le_max_right _ _),
    (add_sub_cancel_right _ _).symm⟩

theorem integral_lefschetz (hs : SmoothProj n d Y) (ha : ClosedTwo Y a)
    (hi : IntegralOn Y a) (hp : rationalReading (uct Y (coClass ha)) ∈ onSpan hs 1) :
    Difference Y d (uct Y (coClass ha)) := by
  obtain ⟨M⟩ := lefschetz_integral hs (local_dolbeault hs) ha hi hp
  exact atlas_difference hs ha M

theorem rational_lefschetz (hs : SmoothProj n d Y) (p : Dual Y)
    (hp : rationalReading p ∈ onSpan hs 1) :
    ∃ m : ℕ, 0 < m ∧ Difference Y d ((m : ℚ) • p) := by
  obtain ⟨m,hm,a,ha,_,he,⟨D⟩⟩ := rational_curvature hs p hp
  obtain ⟨M⟩ := D.atlas (local_dolbeault hs)
  exact ⟨m,hm,he ▸ atlas_difference hs ha M⟩


end OMA.HodgeLelong
