import HodgeIntegralSingular
import Hatcher.Singular.CellularStability

namespace OMA.SkeletalSupport

open CategoryTheory CategoryTheory.Limits AlgebraicTopology Topology
open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles OMA.SegreChains
open OMA.IntegralChains OMA.IntegralSingular OMA.SingularComparison
open scoped Simplicial

noncomputable section

private theorem chain_preimage {K L : ChainComplex AddCommGrpCat ℕ}
    (φ : K ⟶ L) (n : ℕ) (h : Function.Surjective (HomologicalComplex.homologyMap φ n))
    (z : L.X n) (hz : L.d n ((ComplexShape.down ℕ).next n) z = 0) :
    ∃ a : K.X n, K.d n ((ComplexShape.down ℕ).next n) a = 0 ∧
      ∃ b : L.X (n+1), L.d (n+1) n b = z - φ.f n a := by
  let c : L.cycles n := (L.sc n).abCyclesIso.inv ⟨z,hz⟩
  have hc : L.iCycles n c = z := (L.sc n).abCyclesIso_inv_apply_iCycles ⟨z,hz⟩
  obtain ⟨y,hy⟩ := h (L.homologyπ n c)
  obtain ⟨v,hv⟩ := ((AddCommGrpCat.epi_iff_surjective (K.homologyπ n)).mp inferInstance) y
  have hm := ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality φ n) v
  change HomologicalComplex.homologyMap φ n (K.homologyπ n v) =
    L.homologyπ n (HomologicalComplex.cyclesMap φ n v) at hm
  have hi := ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i φ n) v
  change L.iCycles n (HomologicalComplex.cyclesMap φ n v) = φ.f n (K.iCycles n v) at hi
  let B : ShortComplex AddCommGrpCat :=
    ShortComplex.mk (L.toCycles (n+1) n) (L.homologyπ n) (L.toCycles_comp_homologyπ _ _)
  have he : B.Exact := B.exact_of_g_is_cokernel
    (L.homologyIsCokernel (n+1) n ((ComplexShape.down ℕ).prev_eq' rfl))
  have hzero : B.g (c - HomologicalComplex.cyclesMap φ n v) = 0 := by
    change L.homologyπ n (c - HomologicalComplex.cyclesMap φ n v) = 0
    rw [map_sub, ← hm, hv, hy, sub_self]
  obtain ⟨b,hb⟩ := (B.ab_exact_iff.mp he) _ hzero
  refine ⟨K.iCycles n v, ConcreteCategory.congr_hom (K.iCycles_d _ _) v, b, ?_⟩
  have hd := ConcreteCategory.congr_hom (L.toCycles_i (n+1) n) b
  change L.iCycles n (L.toCycles (n+1) n b) = L.d (n+1) n b at hd
  change L.toCycles (n+1) n b = _ at hb
  rw [← hd, hb, map_sub, hc, hi]

variable {S T : Type} [TopologicalSpace S] [TopologicalSpace T]

private def rationalize (T : Type) [TopologicalSpace T] (n : ℕ) :
    (standardZ T).X n →+ Chain n T :=
  rat.toAddMonoidHom.comp (chainEquivZ T n).symm.toAddMonoidHom

private theorem rationalize_equiv (n : ℕ) (z : ZChain n T) :
    rationalize T n (chainEquivZ T n z) = rat z :=
  congrArg rat ((chainEquivZ T n).symm_apply_apply z)

private theorem rationalize_boundary (n : ℕ) (b : (standardZ T).X (n+1)) :
    rationalize T n ((standardZ T).d (n+1) n b) = boundary n (rationalize T (n+1) b) := by
  obtain ⟨w,rfl⟩ := (chainEquivZ T _).surjective b
  rw [← chainEquivZ_boundary, rationalize_equiv, rationalize_equiv, rat_boundary]

abbrev chainMapZ (f : C(S,T)) : standardZ S ⟶ standardZ T :=
  ((singularChainComplexFunctor AddCommGrpCat).obj Zcoeff).map (TopCat.ofHom f)

private theorem rationalize_map (f : C(S,T)) (n : ℕ) (a : (standardZ S).X n) :
    rationalize T n ((chainMapZ f).f n a) = pushAlong f n (rationalize S n a) := by
  obtain ⟨z,rfl⟩ := (chainEquivZ S _).surjective a
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single s q =>
    rw [rationalize_equiv, rat_single, pushAlong_single]
    have h := ConcreteCategory.congr_hom
      (SSet.ι_chainComplexMap_f (sing S) (sing T) (TopCat.toSSet.map (TopCat.ofHom f))
        Zcoeff ((simplexEquiv S n).symm s)) (ULift.up q)
    rw [chainEquivZ_single]
    change (chainMapZ f).f n _ = _ at h
    refine (congrArg (rationalize T n) h).trans ?_
    change rationalize T n ((sing T).ιChainComplex (R := Zcoeff)
      ((simplexEquiv T n).symm (f.comp s)) (ULift.up q)) = _
    rw [← chainEquivZ_single, rationalize_equiv, rat_single]

private theorem closed_smul {n : ℕ} {c : Chain n T} (hc : IsCycle c) (r : ℚ) :
    IsCycle (r • c) := by
  cases n with
  | zero => trivial
  | succ n => exact (map_smul (boundary n) r c).trans (by rw [show boundary n c = 0 from hc, smul_zero])

private theorem closed_standard {n : ℕ} {z : ZChain n T} (hz : IsCycle (rat z)) :
    (standardZ T).d n ((ComplexShape.down ℕ).next n) (chainEquivZ T n z) = 0 := by
  cases n with
  | zero =>
    rw [(standardZ T).shape 0 _ (by decide)]
    rfl
  | succ n =>
    rw [ChainComplex.next_nat_succ]
    have h : zBoundary n z = 0 := rat_injective n ((rat_boundary z).trans
      ((show boundary n (rat z) = 0 from hz).trans (map_zero rat).symm))
    rw [← chainEquivZ_boundary, h, map_zero]

private theorem closed_rational {n : ℕ} {a : (standardZ T).X n}
    (ha : (standardZ T).d n ((ComplexShape.down ℕ).next n) a = 0) :
    IsCycle (rationalize T n a) := by
  cases n with
  | zero => trivial
  | succ n =>
    change boundary n (rationalize T (n+1) a) = 0
    rw [ChainComplex.next_nat_succ] at ha
    rw [← rationalize_boundary, ha, map_zero]

/-- A surjection on ordinary integral homology yields rational representatives
in the source, with a specific bounding singular chain in the target. -/
theorem rational_chain_preimage (f : C(S,T)) (n : ℕ)
    (h : Function.Surjective (HomologicalComplex.homologyMap (chainMapZ f) n))
    (c : Chain n T) (hc : IsCycle c) :
    ∃ a : Chain n S, IsCycle a ∧
      ∃ b : Chain (n+1) T, boundary n b = c - pushAlong f n a := by
  obtain ⟨d,hd,z,hz⟩ := clear_denominators c
  have hz' : IsCycle (rat z) := hz.symm ▸ closed_smul hc (d : ℚ)
  obtain ⟨a,ha,b,hb⟩ := chain_preimage (chainMapZ f) n h _ (closed_standard hz')
  let q := (d : ℚ)⁻¹
  refine ⟨q • rationalize S n a, closed_smul (closed_rational ha) q,
    q • rationalize T (n+1) b, ?_⟩
  have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd
  rw [map_smul, ← rationalize_boundary, hb, map_sub, rationalize_equiv, hz,
    rationalize_map, smul_sub, map_smul]
  rw [show q • ((d : ℚ) • c) = c from inv_smul_smul₀ hd' c]

private theorem closed_push (f : C(S,T)) {n : ℕ} {a : Chain n S} (ha : IsCycle a) :
    IsCycle (pushAlong f n a) := by
  cases n with
  | zero => trivial
  | succ n =>
    change boundary n (pushAlong f (n+1) a) = 0
    rw [pushAlong_boundary, show boundary n a = 0 from ha, map_zero]

private theorem supported_lift {E : Type} [TopologicalSpace E] (X : Set E) (n : ℕ)
    (c : Chain n E) (hin : ChainIn X c) (hc : IsCycle c) :
    ∃ x : Chain n X, IsCycle x ∧ pushAlong (⟨Subtype.val, continuous_subtype_val⟩ : C(X,E)) n x = c := by
  classical
  let f : C(X,(Set.univ : Set X)) :=
    ⟨fun t => ⟨t, Set.mem_univ _⟩, continuous_id.subtype_mk _⟩
  refine ⟨moveChain f n c, ?_, ?_⟩
  · cases n with
    | zero => trivial
    | succ n =>
      change boundary n (moveChain f (n+1) c) = 0
      rw [← moveChain_boundary f c hin, show boundary n c = 0 from hc, map_zero]
  · let g : C(X,E) := ⟨Subtype.val, continuous_subtype_val⟩
    have he : (∑ s ∈ c.support, Finsupp.single s (c s)) = c := Finsupp.sum_single _
    conv_lhs => rw [← he, map_sum, map_sum]
    refine Eq.trans (Finset.sum_congr rfl fun s hs => ?_) he
    rw [moveChain_single_on f s (hin s (Finsupp.mem_support_iff.mp hs)), pushAlong_single]
    rfl

private theorem push_comp (f : C(S,T)) {E : Type} [TopologicalSpace E]
    (g : C(T,E)) (n : ℕ) (a : Chain n S) :
    pushAlong g n (pushAlong f n a) = pushAlong (g.comp f) n a := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single s q => simp only [pushAlong_single]; rfl

/-- Every rational singular cycle carried by a Hausdorff CW complex is
homologous inside it to an official singular cycle on its same-degree skeleton. -/
theorem skeleton_support {E : Type} [TopologicalSpace E] [T2Space E]
    (X : Set E) [CWComplex X] (n : ℕ) (c : Chain n E) (hin : ChainIn X c) (hc : IsCycle c) :
    ∃ a : Chain n E, ChainIn (CWComplex.skeleton X (n : ℕ∞) : Set E) a ∧ IsCycle a ∧
      ∃ b : Chain (n+1) E, ChainIn X b ∧ boundary n b = c - a := by
  let Y : Set E := CWComplex.skeleton X (n : ℕ∞)
  let f : C(Y,X) := ContinuousMap.inclusion (CWComplex.skeleton X (n : ℕ∞)).subset_complex
  let g : C(X,E) := ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨x,hx,he⟩ := supported_lift X n c hin hc
  have onto : Function.Surjective (HomologicalComplex.homologyMap (chainMapZ f) n) :=
    (Hatcher.ClassicalCW.skeletonToSpaceHomologyStability X n n).1 le_rfl
  obtain ⟨a,ha,b,hb⟩ := rational_chain_preimage f n onto x hx
  refine ⟨pushAlong (g.comp f) n a, ?_, closed_push _ ha, pushAlong g (n+1) b, ?_, ?_⟩
  · exact pushAlong_supported _ (X := Set.univ) (fun y _ => y.property) _ (fun _ _ _ => Set.mem_univ _)
  · exact pushAlong_supported _ (X := Set.univ) (fun x _ => x.property) _ (fun _ _ _ => Set.mem_univ _)
  · rw [pushAlong_boundary, hb, map_sub, push_comp]
    exact congrArg (fun u => u - pushAlong (g.comp f) n a) he

end
end OMA.SkeletalSupport
