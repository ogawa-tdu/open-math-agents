import HPLDivisor
import HPLCap
import HPLNormalPL
import HPLSliceTransverse
import HPLSliceRegular

/-! Homological support on smooth analytic surfaces before any use of Chow. -/
noncomputable section
namespace OMA.HodgeLelong
open OMA.S_wp_hodge_conjecture OMA.HodgeLefschetz OMA.HodgeKodaira OMA.HodgePD
open OMA.HodgeFiniteness OMA.HodgeRank OMA.HodgeBlocks OMA.HodgeFourReduction OMA.HodgeFourCycles
open OMA.HodgeCut OMA.FS OMA.FS.Projector OMA.HodgeWeak OMA.HodgeStrict OMA.HodgeLocal
open OMA.PeriodReduction
open Set Filter
open scoped Topology
variable {n d : ℕ} {Y : Set (HSpace n)} {L : HolLine Y d} {a b : Co n 2}

open OMA.HodgeGreen.Regularity OMA.R_wp_hodge_conjecture_R3
variable {X : Set (HSpace n)}

def AnalyticCarrier (Y : Set (HSpace n)) (z : Ordinary Y 2) : Prop :=
  ∃ Z : Set (HSpace n), ∃ i : Z ⊆ Y, IsCompact Z ∧ IsConnected Z ∧ Charts Z 2 ∧
    z ∈ LinearMap.range (push i 2)

theorem AnalyticDivisor.supports (hs : SmoothProj n 3 Y) {p : Dual Y}
    (h : AnalyticDivisor Y 2 p) : AnalyticCarrier Y (rationalDuality hs p) := by
  obtain ⟨D,hD,_,hc,hn,hz⟩ := h
  have sub : D.support ⊆ Y := fun _ he => he.1
  obtain ⟨a,ha,rfl,ex⟩ := hD.2
  refine ⟨D.support,sub,hc,hn,hz,?_⟩
  rw [rationalDuality,PDual_uct,PDMap_apply]
  exact analytic_cap hs hc hz sub ha ex 2 ⟨orientedClass hs,rfl⟩

theorem lefschetz_homology (hs : SmoothProj n 3 Y)
    (p : Dual Y) (hp : rationalReading p ∈ onSpan hs 1) :
    ∃ m : ℕ, 0 < m ∧ ∃ u v : Ordinary Y 2, AnalyticCarrier Y u ∧ AnalyticCarrier Y v ∧
      (m : ℚ) • rationalDuality hs p = u - v := by
  obtain ⟨m,hm,u,v,hu,hv,e⟩ := lefschetz_divisors (e := 2) hs (by decide) p hp
  refine ⟨m,hm,_,_,hu.supports hs,hv.supports hs,?_⟩
  rw [← map_smul,e,map_sub]

theorem section_diagonal (hs : SmoothProj n 4 X) (hy : SmoothProj n 3 Y)
    (sub : Y ⊆ X) (l : HyperplaneForm n) (cut : Y = sectionOf X l)
    (z : Ordinary Y 2) (hz : z ∈ diagonal Y 3 2) :
    ∃ m : ℕ, 0 < m ∧ ∃ u v : Ordinary Y 2, AnalyticCarrier Y u ∧ AnalyticCarrier Y v ∧
      (m : ℚ) • z = u - v := by
  obtain ⟨p,rfl⟩ := (rationalDuality hy).surjective z
  exact lefschetz_homology hy p ((pd_diagonal_iff hy (section_blocks hs hy sub l cut) p).mp hz)


end OMA.HodgeLelong
