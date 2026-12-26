import HPLBertini

/-! The linear system on O(1) cuts out the official projectivized
kernel. Almost every coefficient vector gives a transverse section. -/
noncomputable section
namespace OMA.HodgeLelong
open OMA.S_wp_hodge_conjecture OMA.HodgeKodaira OMA.HodgeWeak OMA.HodgeCut
open OMA.HodgeFourCycles Set Filter
variable {n d : ℕ} {Y : Set (HSpace n)}

def linearForm (c : Coordinates n) : HyperplaneForm n where
  toFun z := ∑ j, c j * z j
  map_add' z w := by simp [mul_add,Finset.sum_add_distrib]
  map_smul' a z := by
    simp only [Pi.smul_apply,RingHom.id_apply,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

theorem linear_zeros (hs : SmoothProj n d Y) (c : Coordinates n) :
    (combine (coordinate hs) c).zeros = sectionOf Y (linearForm c) := by
  ext x
  by_cases hx : x ∈ Y
  · obtain ⟨i,hi⟩ := (standard hs).cover x hx
    change Fin (n+1) at i
    obtain ⟨_,_,eq⟩ := hs.1
    obtain ⟨z,hz,rfl,_⟩ := (eq x).mp hx
    have hzi := (projPt_mem_chartOpen i z).mp hi
    rw [(combine (coordinate hs) c).zeros_iff hx hi,sectionOf,Set.mem_inter_iff,
      and_iff_right hx,projPt_mem_projectivized_iff hz,LinearMap.mem_ker]
    change (∑ j, c j * ratio i j (projPt z)) = 0 ↔ (∑ j, c j * z j) = 0
    simp only [ratio_projPt,← mul_div_assoc,← Finset.sum_div]
    exact div_eq_zero_iff.trans (or_iff_left hzi)
  · simp [Section.zeros,sectionOf,hx]

theorem transverse_hyperplane_avoid (hs : SmoothProj n d Y)
    {S : Set Y} (hS : S.Countable) :
    ∃ (l : HyperplaneForm n) (s : Section (standard hs)), l ≠ 0 ∧
      Transverse s ∧ Regular s ∧ s.zeros = sectionOf Y l ∧ ∀ x ∈ S, x.val ∉ s.zeros := by
  obtain ⟨D,hD,hd⟩ := TopologicalSpace.exists_countable_dense Y
  have h : SpansJets (coordinate hs) := standard_spans_jets hs
  obtain ⟨c,tr,hc⟩ := ((transverse_ae hs h).and (countable_avoid hs h (hD.union hS))).exists
  have reg : Regular (combine (coordinate hs) c) := hd.mono (fun x hx => hc x (Or.inl hx))
  refine ⟨linearForm c,combine (coordinate hs) c,?_,tr,reg,linear_zeros hs c,
    fun x hx he => he.2 (hc x (Or.inr hx))⟩
  intro hl
  obtain ⟨x,hx⟩ := hs.2.1.nonempty
  obtain ⟨y,_,hy⟩ := mem_closure_iff_nhds.mp (reg ⟨x,hx⟩) _ univ_mem
  apply (show y.val ∉ (combine (coordinate hs) c).zeros from fun h => h.2 hy)
  rw [linear_zeros,hl]
  obtain ⟨_,_,eq⟩ := hs.1
  obtain ⟨z,hz,he,_⟩ := (eq _).mp y.property
  exact ⟨y.property,z,LinearMap.mem_ker.mpr rfl,hz,he⟩

theorem transverse_hyperplane (hs : SmoothProj n d Y) :
    ∃ (l : HyperplaneForm n) (s : Section (standard hs)), Transverse s ∧
      s.zeros = sectionOf Y l := by
  obtain ⟨l,s,_,ht,_,he,_⟩ := transverse_hyperplane_avoid hs Set.countable_empty
  exact ⟨l,s,ht,he⟩

end OMA.HodgeLelong
