import HodgeSmoothRelativeFamily
import Mathlib.Topology.MetricSpace.Thickening

/-! A smooth boundary of a continuous rational chain has a smooth filling in
a compact smooth neighborhood retract, with its boundary preserved exactly. -/
namespace OMA.SmoothRelativeApprox
open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
private theorem commutes {n : ℕ} (f : Simplex n E → Simplex n E)
    (g : Simplex (n+1) E → Simplex (n+1) E)
    (h : ∀ s i, simplexFace (g s) i = f (simplexFace s i)) (b : Chain (n+1) E) :
    boundary n (Finsupp.lmapDomain ℚ ℚ g b) = Finsupp.lmapDomain ℚ ℚ f (boundary n b) := by
  induction b using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add,ha,hb]
  | single s q =>
    rw [Finsupp.lmapDomain_apply,Finsupp.mapDomain_single,boundary_single,boundary_single,map_sum]
    simp only [Finsupp.lmapDomain_apply,Finsupp.mapDomain_single,h]

/-- Relative smoothing of a supported continuous filling. Only its boundary
is required to have smooth simplices in its support. -/
theorem exists_smooth_filling {X U : Set E} (hX : IsCompact X) (hU : IsOpen U) (hXU : X ⊆ U)
    {r : E → E} (hr : ∀ k : ℕ, ContDiff ℝ k r) (hm : Set.MapsTo r U X) (he : Set.EqOn r id X)
    {n : ℕ} (b : Chain (n+1) E) (hb : ChainIn X b) (hc : IsSmoothChain (boundary n b)) :
    ∃ b' : Chain (n+1) E, IsSmoothChain b' ∧ ChainIn X b' ∧ boundary n b' = boundary n b := by
  classical
  obtain ⟨δ,hδ,hin⟩ := hX.exists_cthickening_subset_open hU hXU
  obtain ⟨F,hF⟩ := exists_approximation (E := E) (n+1) hδ
  let R : C(E,E) := ⟨r,(hr 0).continuous⟩
  let g (k : ℕ) (s : Simplex k E) := R.comp (F k s)
  have hface (s : Simplex (n+1) E) (i : Fin (n+2)) :
      simplexFace (g (n+1) s) i = g n (simplexFace s i) := by
    change R.comp (simplexFace (F (n+1) s) i) = R.comp (F n (simplexFace s i))
    rw [hF.faces n (by omega)]
  let b' := Finsupp.lmapDomain ℚ ℚ (g (n+1)) b
  have image {s : Simplex (n+1) E} (hs : b' s ≠ 0) : s ∈ g (n+1) '' (b.support : Set _) := by
    by_contra h
    exact hs (Finsupp.mapDomain_of_not_mem_image_support h)
  refine ⟨b',?_,?_,?_⟩
  · intro s hs
    obtain ⟨t,ht,rfl⟩ := image hs
    obtain ⟨e,hed,hee⟩ := hF.smooth (n+1) le_rfl t
    exact ⟨r ∘ e,fun k => (hr k).comp (hed k),fun x => congrArg r (hee x)⟩
  · intro s hs x
    obtain ⟨t,ht,rfl⟩ := image hs
    apply hm (hin ?_)
    apply Metric.mem_cthickening_of_dist_le _ (t x) δ X (hb t (Finsupp.mem_support_iff.mp ht) x)
    rw [dist_eq_norm]
    exact hF.near (n+1) le_rfl t x
  · rw [show b' = Finsupp.lmapDomain ℚ ℚ (g (n+1)) b from rfl,commutes _ _ hface]
    change Finsupp.mapDomain _ _ = _
    apply (Finsupp.mapDomain_congr (g := id) ?_).trans Finsupp.mapDomain_id
    intro s hs
    have hn := Finsupp.mem_support_iff.mp hs
    change R.comp (F n s) = s
    rw [hF.fixes n (by omega) s (hc s hn)]
    exact ContinuousMap.ext (fun x => he (chainIn_boundary hb s hn x))

end
end OMA.SmoothRelativeApprox
