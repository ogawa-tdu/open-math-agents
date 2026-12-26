import HPLFamily

/-! Vanishing at a fixed point is a proper linear condition on section
coefficients. Thus a countable set of prescribed points is avoided almost
everywhere in the same coefficient space used for transversality. -/
noncomputable section
namespace OMA.HodgeLelong
open OMA.S_wp_hodge_conjecture OMA.HodgeLefschetz OMA.HodgeKodaira
open MeasureTheory Set Filter
variable {n d : ℕ} {Y : Set (HSpace n)} {L : HolLine Y d}
  {ι : Type} [Fintype ι] {s : ι → Section L}

theorem jets_cover (hs : SmoothProj n d Y) (h : SpansJets s) {x : HSpace n} (hx : x ∈ Y)
    {i : L.ι} (hi : x ∈ L.U i) : ∃ j, (s j).val i x ≠ 0 := by
  obtain ⟨U,V,g,_,hg,_,hxV,im,_,_,inj⟩ := hs.2.2 x hx
  have mem : x ∈ (fun t => projPt (g t)) '' U := by rw [im]; exact ⟨hx,hxV⟩
  obtain ⟨u,hu,rfl⟩ := mem
  obtain ⟨a,ha,_⟩ := h hg hu (inj u hu) i hi 1 0
  by_contra! e
  simp [e] at ha

theorem jets_generated (hs : SmoothProj n d Y) (h : SpansJets s) : Generated L := by
  let e := Fintype.equivFin ι
  refine ⟨_,fun k => s (e.symm k),fun x hx => ?_⟩
  obtain ⟨i,hi⟩ := L.cover x hx
  obtain ⟨j,hj⟩ := jets_cover hs h hx hi
  exact ⟨e j,i,hi,by simpa using hj⟩

def evalAt (s : ι → Section L) (i : L.ι) (x : HSpace n) : (ι → ℂ) →ₗ[ℂ] ℂ where
  toFun c := ∑ j, c j * (s j).val i x
  map_add' c b := by simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib]
  map_smul' t c := by simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_assoc,Finset.mul_sum]

theorem evalAt_ker_ne_top (hs : SmoothProj n d Y) (h : SpansJets s) {x} (hx : x ∈ Y)
    {i : L.ι} (hi : x ∈ L.U i) : LinearMap.ker (evalAt s i x) ≠ ⊤ := by
  classical
  obtain ⟨j,hj⟩ := jets_cover hs h hx hi
  intro eq
  have he : Pi.single j 1 ∈ LinearMap.ker (evalAt s i x) := by rw [eq]; exact Submodule.mem_top
  exact hj (by simpa [evalAt,Pi.single_apply] using (LinearMap.mem_ker.mp he))

theorem countable_avoid (hs : SmoothProj n d Y) (h : SpansJets s)
    {S : Set Y} (hS : S.Countable) :
    ∀ᵐ c : ι → ℂ, ∀ x ∈ S, (combine s c).NZ x.val := by
  refine (ae_ball_iff hS).mpr fun x _ => ?_
  obtain ⟨i,hi⟩ := L.cover x.val x.property
  let P := (LinearMap.ker (evalAt s i x.val)).restrictScalars ℝ
  have hp : P ≠ ⊤ := by
    intro he
    apply evalAt_ker_ne_top hs h x.property hi
    apply top_unique
    intro c hc
    change c ∈ P
    rw [he]
    exact hc
  rw [ae_iff]
  refine measure_mono_null ?_ (Measure.addHaar_submodule volume P hp)
  intro c hc
  change evalAt s i x.val c = 0
  by_contra hne
  exact hc ⟨i,hi,hne⟩

end OMA.HodgeLelong
