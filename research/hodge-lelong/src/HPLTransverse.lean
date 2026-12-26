import HPLCartier
import HKMetricCover

/-! Transversality of a holomorphic section, witnessed in a local frame. -/
noncomputable section
namespace OMA.HodgeLelong
open OMA.S_wp_hodge_conjecture OMA.HodgeKodaira
variable {n d : ℕ} {Y : Set (HSpace n)} {L : HolLine Y d}

def TransverseAt (s : Section L) (x : HSpace n) : Prop :=
  ∃ (P : Patch L) (u : HChartSpace d), u ∈ P.U ∧ projPt (P.g u) = x ∧
    fderiv ℂ (fun t => s.val P.i (projPt (P.g t))) u ≠ 0

def Transverse (s : Section L) : Prop := ∀ x ∈ s.zeros, TransverseAt s x

end OMA.HodgeLelong
