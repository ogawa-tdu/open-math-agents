import HPLConnected
import HPLHyperplane
import HPLCharts

/-! Smooth connected hyperplane cuts in the official projector model. -/
noncomputable section
namespace OMA.HodgeLelong
open OMA.S_wp_hodge_conjecture OMA.HodgeKodaira OMA.HodgeWeak OMA.HodgeCut
open Set
variable {n d : ℕ} {Y : Set (HSpace n)}

theorem smooth_hyperplane_avoid (hs : SmoothProj n (d+1) Y) (hd : 1 ≤ d)
    {S : Set Y} (hS : S.Countable) :
    ∃ l : HyperplaneForm n, l ≠ 0 ∧ SmoothProj n d (sectionOf Y l) ∧
      ∀ x ∈ S, x.val ∉ sectionOf Y l := by
  obtain ⟨l,s,hn,ht,_,he,ha⟩ := transverse_hyperplane_avoid hs hS
  refine ⟨l,hn,?_,by rwa [← he]⟩
  rw [← he]
  exact transverse_smooth hs ht (by rw [he]; exact section_proj hs.1 l)
    (by rw [he]; exact cut_connected_of_two_le hs (by omega) l)

theorem smooth_hyperplane (hs : SmoothProj n 2 Y) :
    ∃ l : HyperplaneForm n, SmoothProj n 1 (sectionOf Y l) := by
  obtain ⟨l,_,h,_⟩ := smooth_hyperplane_avoid (d := 1) hs le_rfl Set.countable_empty
  exact ⟨l,h⟩

end OMA.HodgeLelong
