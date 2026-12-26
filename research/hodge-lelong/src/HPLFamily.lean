import HPLJetTwist
import HPLCartier

/-! Linear combinations in a finite family of global holomorphic sections. -/
noncomputable section
namespace OMA.HodgeLelong
open OMA.S_wp_hodge_conjecture OMA.HodgeLefschetz OMA.HodgeKodaira OMA.HodgePD
open OMA.HodgeFiniteness OMA.HodgeRank OMA.HodgeBlocks OMA.HodgeFourReduction OMA.HodgeFourCycles
open OMA.HodgeCut OMA.FS OMA.FS.Projector OMA.HodgeWeak OMA.HodgeStrict OMA.HodgeLocal
open OMA.PeriodReduction
open Set Filter
open scoped Topology
variable {n d : ℕ} {Y : Set (HSpace n)} {L : HolLine Y d} {a b : Co n 2}

variable {ι : Type} [Fintype ι]

def combine (s : ι → Section L) (c : ι → ℂ) : Section L where
  val i x := ∑ j, c j * (s j).val i x
  hol i _ _ hg u hu hx := by
    exact DifferentiableAt.fun_sum fun j _ =>
      ((s j).hol i hg u hu hx).const_mul (c j)
  glue i k x hx hi hk := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [(s j).glue i k x hx hi hk,mul_left_comm]


end OMA.HodgeLelong
