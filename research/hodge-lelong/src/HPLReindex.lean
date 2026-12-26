import HPLMoving
import HPLGeneric

/-! A family separating first jets can be indexed by a nonempty
finite ordinal, including the case of vacuous jet conditions. -/
noncomputable section
namespace OMA.HodgeLelong
open OMA.S_wp_hodge_conjecture OMA.HodgeKodaira
variable {n d : ℕ} {Y : Set (HSpace n)}

theorem JetGenerated.exists_fin {L : HolLine Y d} (h : JetGenerated L) :
    ∃ (m : ℕ) (t : Fin (m+1) → Section L), SpansJets t := by
  obtain ⟨m,s,hs⟩ := h
  let e := Fintype.equivFin (Fin m × Fin (n+1))
  let t : Fin (Fintype.card (Fin m × Fin (n+1)) + 1) → Section L :=
    Fin.cons (Section.vanish L) (fun k => s (e.symm k))
  refine ⟨_,t,?_⟩
  intro U g u hg hu hi i hx
  apply jet_criterion
  intro a v he
  apply (hs hg hu hi i hx).separates a v
  intro j
  have eq : t (e j).succ = s j := by simp [t]
  simpa only [eq] using he (e j).succ

end OMA.HodgeLelong
