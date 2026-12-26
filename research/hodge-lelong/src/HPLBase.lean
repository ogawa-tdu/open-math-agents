import HSPMain
import HLMain

/-! The zero locus of a section, taken inside the given projective variety. -/
noncomputable section
namespace OMA.HodgeKodaira
open OMA.S_wp_hodge_conjecture
variable {n d : ℕ} {Y : Set (HSpace n)} {L : HolLine Y d}

def Section.zeros (s : Section L) : Set (HSpace n) := {x | x ∈ Y ∧ ¬s.NZ x}

theorem Section.zeros_iff (s : Section L) {x} (hx : x ∈ Y) {i : L.ι} (hi : x ∈ L.U i) :
    x ∈ s.zeros ↔ s.val i x = 0 := by
  simp [Section.zeros,hx,s.nz_iff hx hi]

end OMA.HodgeKodaira
