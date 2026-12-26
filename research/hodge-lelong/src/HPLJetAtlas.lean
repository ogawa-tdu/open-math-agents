import HPLJetTwist
import HPLTwist

/-! Jet separation on the same atlas as the singular Čech comparison. -/
noncomputable section
namespace OMA.HodgeLelong
open OMA.S_wp_hodge_conjecture OMA.HodgeLefschetz OMA.HodgeKodaira OMA.HodgePD
variable {n d : ℕ} {Y : Set (HSpace n)} {L : HolLine Y d} {a b : Co n 2}

theorem restrictTwist_jets (hs : SmoothProj n d Y) (M : AtlasModel Y d a)
    {H : AtlasModel Y d b} (T : CoordinateAtlas H) (q : ℕ)
    {ι : Type} [Fintype ι] (s : ι → Section (twist (ofAtlas M) (standard hs) q))
    (h : SpansJets s) :
    SpansJets (fun j => restrictTwist hs M q T (s j)) := by
  intro U g u hg hu hi i hx
  exact h hg hu hi (i.1,T.π i.2) ⟨hx.1,T.chart _ hx.2⟩

theorem jet_twists (hs : SmoothProj n d Y) (M : AtlasModel Y d a)
    {H : AtlasModel Y d b} (T : CoordinateAtlas H) :
    ∃ N : ℕ, ∀ q : ℕ, N ≤ q →
      ∃ (m : ℕ) (s : Fin m × Fin (n+1) → Section (ofAtlas (M.twist H q))), SpansJets s := by
  obtain ⟨N,hN⟩ := kodaira_global_generation hs (ofAtlas M)
  refine ⟨N+1,?_⟩
  rintro (_|q) hq
  · omega
  obtain ⟨m,s,h⟩ := twist_spans_jets hs (hN q (Nat.le_of_succ_le_succ hq))
  exact ⟨m,_,restrictTwist_jets hs M T (q+1) s h⟩

end OMA.HodgeLelong
