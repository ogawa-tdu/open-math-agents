import HRSRamified
import HRSChow
import HRSSmall
import HRSBoundedGraph
import HRSManifoldLocal

/-! The isolated-point proof of Chow for surfaces and of the project
version of the Lefschetz divisor theorem. The independent homogeneous
cone argument in HRSChow covers all projective dimensions. -/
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

open OMA.R_wp_hodge_conjecture_R3

theorem surface_of_extension (hc : IsCompact Y) (hn : IsConnected Y) (ch : Charts Y 2) :
    ProjAlg n Y :=
  chow_of_isolated (isolated n) hc hn ch

theorem divisor11_via_extension (hs : SmoothProj n 3 Y) : Divisor11 hs :=
  divisor11_of_isolated hs (isolated n)

theorem middle_via_extension (hs : SmoothProj n 4 Y) : AtDegree Y 4 2 ↔ Primitive22 hs :=
  fourfold_of_isolated hs (isolated n)

theorem section_flags {X : Set (HSpace n)} (hs : SmoothProj n 4 X) (ht : SmoothProj n 3 Y)
    (l : HyperplaneForm n) (cut : Y = sectionOf X l) :
    diagonal Y 3 2 = flagSpan Y ∧ AtDegree Y 3 2 := by
  have sub : Y ⊆ X := cut.symm ▸ (show sectionOf X l ⊆ X from inter_subset_left)
  have split := section_blocks hs ht sub l cut
  have div := divisor11_via_extension ht
  exact ⟨le_antisymm ((divisor11_iff ht split).mp div) (flag_diagonal Y),
    (atDegree_iff ht 2).mpr (divisors_of_flags ht split div)⟩

theorem fourfold_curves (hs : SmoothProj n 4 Y) : AtDegree Y 4 1 := by
  obtain ⟨l,_,ht,_⟩ := smooth_hyperplane_avoid (d := 3) hs (by decide) countable_empty
  have iso := OMA.HodgeIndex.trace_iso hs ht inter_subset_left l rfl
  exact (atDegree_iff hs 1).mpr (curves_of_flags hs ht inter_subset_left l rfl iso.2
    (divisor11_via_extension ht))

theorem fourfold_remaining (hs : SmoothProj n 4 Y) :
    Fourfold Y ↔ Primitive22 hs ∧ AtDegree Y 4 3 := by
  rw [fourfold_iff_degrees hs,← atDegree_iff hs,← atDegree_iff hs,← atDegree_iff hs,
    middle_via_extension hs, and_iff_right (fourfold_curves hs)]

end OMA.HodgeStein
