import HodgeSurfaceClasses
import HodgeNormalizeTwo

namespace OMA.SegreChains

open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles OMA.SegreProducts
open scoped BigOperators

variable {E F G : Type*} [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace G]

noncomputable def productTwo (α : Simplex 2 E → ℚ) (β : Simplex 2 F → ℚ)
    (s : Simplex 2 (E × F)) : ℚ :=
  α ((ContinuousMap.fst : C(E × F,E)).comp s) + β ((ContinuousMap.snd : C(E × F,F)).comp s)

theorem productTwo_closed {X : Set E} {Y : Set F}
    {α : Simplex 2 E → ℚ} {β : Simplex 2 F → ℚ}
    (hα : IsTwoCocycleOn X α) (hβ : IsTwoCocycleOn Y β) :
    IsTwoCocycleOn (X ×ˢ Y) (productTwo α β) := by
  intro s hs
  have ha := hα ((ContinuousMap.fst : C(E × F,E)).comp s) (fun t => (hs t).1)
  have hb := hβ ((ContinuousMap.snd : C(E × F,F)).comp s) (fun t => (hs t).2)
  simp only [productTwo, mul_add, Finset.sum_add_distrib]
  exact (congrArg₂ (· + ·) ha hb).trans (zero_add _)

theorem product_normalization_cap {X : Set E} {Y : Set F}
    {α : Simplex 2 E → ℚ} {β : Simplex 2 F → ℚ}
    (hα : IsTwoCocycleOn X α) (hβ : IsTwoCocycleOn Y β) :
    capFourHomology (X ×ˢ Y) (productTwo α β) (productTwo_closed hα hβ) =
      capFourHomology _ (productTwo (normalizeTwo α) (normalizeTwo β))
        (productTwo_closed (normalizeTwo_closed hα) (normalizeTwo_closed hβ)) := by
  let ψ (s : Simplex 1 (E × F)) :=
    normalizationEdge α ((ContinuousMap.fst : C(E × F,E)).comp s) +
    normalizationEdge β ((ContinuousMap.snd : C(E × F,F)).comp s)
  apply capFourHomology_eq_of_coboundary _ _ _ _ _ ψ
  intro s _
  have ha := normalization_coboundary α ((ContinuousMap.fst : C(E × F,E)).comp s)
  have hb := normalization_coboundary β ((ContinuousMap.snd : C(E × F,F)).comp s)
  simp only [coboundaryOne] at ha hb
  simp only [productTwo, coboundaryOne, ψ]
  change _ = (normalizationEdge α (simplexFace ((ContinuousMap.fst : C(E × F,E)).comp s) 0) +
      normalizationEdge β (simplexFace ((ContinuousMap.snd : C(E × F,F)).comp s) 0)) -
    (normalizationEdge α (simplexFace ((ContinuousMap.fst : C(E × F,E)).comp s) 1) +
      normalizationEdge β (simplexFace ((ContinuousMap.snd : C(E × F,F)).comp s) 1)) +
    (normalizationEdge α (simplexFace ((ContinuousMap.fst : C(E × F,E)).comp s) 2) +
      normalizationEdge β (simplexFace ((ContinuousMap.snd : C(E × F,F)).comp s) 2))
  linear_combination ha + hb

noncomputable def pushAlong (f : C(E,F)) (k : ℕ) : Chain k E →ₗ[ℚ] Chain k F :=
  Finsupp.linearCombination ℚ (fun s => Finsupp.single (f.comp s) 1)

theorem pushAlong_single (f : C(E,F)) {k : ℕ} (s : Simplex k E) (q : ℚ) :
    pushAlong f k (Finsupp.single s q) = Finsupp.single (f.comp s) q := by
  simp [pushAlong, Finsupp.smul_single]

noncomputable def atLeft (x : E) : C(F,E×F) := (ContinuousMap.const _ x).prodMk (ContinuousMap.id _)
noncomputable def atRight (y : F) : C(E,E×F) := (ContinuousMap.id _).prodMk (ContinuousMap.const _ y)

/-- Naturality of the Alexander–Whitney cap with respect to a continuous ambient map,
on chains before passing to homology. -/
theorem cap_pushAlong (f : C(E,F)) (φ : Simplex 2 F → ℚ) (k : ℕ) (c : Chain (k+2) E) :
    capTwo k φ (pushAlong f (k+2) c) =
      pushAlong f k (capTwo k (fun s => φ (f.comp s)) c) := by
  classical
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp [map_add, hc, hd]
  | single s q => rw [pushAlong_single, capTwo_single, capTwo_single, pushAlong_single]; rfl

theorem cap_left_fiber (x : E) (α : Simplex 2 E → ℚ) (β : Simplex 2 F → ℚ) (c : Chain 4 F) :
    capTwo 2 (productTwo (normalizeTwo α) β) (pushAlong (atLeft x) 4 c) =
      pushAlong (atLeft x) 2 (capTwo 2 β c) := by
  rw [cap_pushAlong]
  have e : (fun s : Simplex 2 F => productTwo (normalizeTwo α) β ((atLeft x).comp s)) = β := by
    funext s
    change α (ContinuousMap.const _ x) - α (ContinuousMap.const _ x) + β s = β s
    abel
  rw [e]

theorem cap_right_fiber (y : F) (α : Simplex 2 E → ℚ) (β : Simplex 2 F → ℚ) (c : Chain 4 E) :
    capTwo 2 (productTwo α (normalizeTwo β)) (pushAlong (atRight y) 4 c) =
      pushAlong (atRight y) 2 (capTwo 2 α c) := by
  rw [cap_pushAlong]
  have e : (fun s : Simplex 2 E => productTwo α (normalizeTwo β) ((atRight y).comp s)) = α := by
    funext s
    change α s + (β (ContinuousMap.const _ y) - β (ContinuousMap.const _ y)) = α s
    abel
  rw [e]

private theorem stair_cap_unit (s : Simplex 2 E) (t : Simplex 2 F) (f g : Fin 5 → Fin 3)
    (α : Simplex 2 E → ℚ) (β : Simplex 2 F → ℚ) :
    capTwo 2 (productTwo α β) (unitChain (stair s t f g)) =
      Finsupp.single (stair s t ![f 2,f 3,f 4] ![g 2,g 3,g 4])
        (α (vertexPull s ![f 0,f 1,f 2]) + β (vertexPull t ![g 0,g 1,g 2])) := by
  have hf (m : Fin 5 → Fin 3) : m ∘ frontIndex (by decide : 3 ≤ 5) = ![m 0,m 1,m 2] := by
    funext i; fin_cases i <;> rfl
  have hb (m : Fin 5 → Fin 3) : m ∘ (backIndex (k := 2)) = ![m 2,m 3,m 4] := by
    funext i; fin_cases i <;> rfl
  rw [unitChain, capTwo_single, one_mul]
  change Finsupp.single
    ((vertexPull (vertexPull s f) backIndex).prodMk (vertexPull (vertexPull t g) backIndex))
    (α (vertexPull (vertexPull s f) (frontIndex (by decide))) +
      β (vertexPull (vertexPull t g) (frontIndex (by decide)))) = _
  simp only [vertexPull_comp, hf, hb, stair]

private theorem triangle_id (s : Simplex 2 E) : vertexPull s ![0,1,2] = s := by
  have e : (![0,1,2] : Fin 3 → Fin 3) = id := by decide
  rw [e]
  ext u
  simp [vertexPull]

/-- On the six oriented (2,2)-shuffles, a normalized degree-two projection
cochain sees only the paths XXYY and YYXX. -/
theorem cap_shuffle22_simplex {X : Set E} {Y : Set F}
    {α : Simplex 2 E → ℚ} {β : Simplex 2 F → ℚ} (hα : IsTwoCocycleOn X α)
    (hβ : IsTwoCocycleOn Y β) (s : Simplex 2 E) (hs : ∀ u, s u ∈ X)
    (t : Simplex 2 F) (ht : ∀ u, t u ∈ Y) :
    capTwo 2 (productTwo (normalizeTwo α) (normalizeTwo β)) (shuffle22Simplex s t) =
      Finsupp.single (stair s t ![2,2,2] ![0,1,2]) (normalizeTwo α s) +
      Finsupp.single (stair s t ![0,1,2] ![2,2,2]) (normalizeTwo β t) := by
  have a0 := normalizeTwo_repeat_first hα s hs 0 0
  have a1 := normalizeTwo_repeat_first hα s hs 0 1
  have a2 := normalizeTwo_repeat_last hα s hs 0 1
  have b0 := normalizeTwo_repeat_first hβ t ht 0 0
  have b1 := normalizeTwo_repeat_first hβ t ht 0 1
  have b2 := normalizeTwo_repeat_last hβ t ht 0 1
  have v2 (a b c d e : Fin 3) : (![a,b,c,d,e] : Fin 5 → Fin 3) 2 = c := rfl
  have v3 (a b c d e : Fin 3) : (![a,b,c,d,e] : Fin 5 → Fin 3) 3 = d := rfl
  have v4 (a b c d e : Fin 3) : (![a,b,c,d,e] : Fin 5 → Fin 3) 4 = e := rfl
  simp only [shuffle22Simplex, map_add, map_sub, stair_cap_unit]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, v2, v3, v4,
    a0, a1, a2, b0, b1, b2, triangle_id, zero_add, add_zero, Finsupp.single_zero, sub_zero]

noncomputable def lastVertex (s : Simplex 2 E) := s (_root_.stdSimplex.vertex (2 : Fin 3))

private theorem triangle_last (s : Simplex 2 E) :
    vertexPull s ![2,2,2] = ContinuousMap.const _ (lastVertex s) := by
  have e : (![2,2,2] : Fin 3 → Fin 3) = fun _ => 2 := by decide
  rw [e]
  ext u
  apply congrArg s
  apply Subtype.ext
  funext j
  change (FunOnFinite.linearMap ℝ ℝ (fun _ : Fin 3 => (2 : Fin 3)) u.val) j =
    (Pi.single (2 : Fin 3) 1 : Fin 3 → ℝ) j
  by_cases h : (2 : Fin 3) = j
  · subst j
    simpa [FunOnFinite.linearMap_apply_apply] using u.property.2
  · simp [FunOnFinite.linearMap_apply_apply, h, Ne.symm h]

private theorem stair_left (s : Simplex 2 E) (t : Simplex 2 F) :
    stair s t ![2,2,2] ![0,1,2] = (atLeft (lastVertex s)).comp t := by
  rw [stair, triangle_last, triangle_id]; rfl

private theorem stair_right (s : Simplex 2 E) (t : Simplex 2 F) :
    stair s t ![0,1,2] ![2,2,2] = (atRight (lastVertex t)).comp s := by
  rw [stair, triangle_last, triangle_id]; rfl

theorem shuffle22_sum (a : Chain 2 E) (b : Chain 2 F) :
    shuffle22 a b = ∑ s ∈ a.support, ∑ t ∈ b.support, (a s * b t) • shuffle22Simplex s t := by
  classical
  have ea : (∑ s ∈ a.support, Finsupp.single s (a s)) = a := Finsupp.sum_single _
  have eb : (∑ t ∈ b.support, Finsupp.single t (b t)) = b := Finsupp.sum_single _
  calc
    _ = shuffle22 (∑ s ∈ a.support, Finsupp.single s (a s)) (∑ t ∈ b.support, Finsupp.single t (b t)) :=
      congrArg₂ (fun A B => shuffle22 A B) ea.symm eb.symm
    _ = _ := by
      simp only [map_sum, LinearMap.sum_apply, shuffle22_single]
      exact Finset.sum_comm

private theorem pushAlong_sum (f : C(E,F)) {k : ℕ} (a : Chain k E) :
    pushAlong f k a = ∑ s ∈ a.support, Finsupp.single (f.comp s) (a s) := by
  classical
  have ea : (∑ s ∈ a.support, Finsupp.single s (a s)) = a := Finsupp.sum_single _
  calc
    _ = pushAlong f k (∑ s ∈ a.support, Finsupp.single s (a s)) := congrArg _ ea.symm
    _ = _ := by simp only [map_sum, pushAlong_single]

/-- The cap of an arbitrary product chain is a sum of actual ruling chains,
weighted by evaluations on the simplices in the opposite factor. -/
theorem cap_shuffle22 {X : Set E} {Y : Set F}
    {α : Simplex 2 E → ℚ} {β : Simplex 2 F → ℚ} (hα : IsTwoCocycleOn X α)
    (hβ : IsTwoCocycleOn Y β) (a : Chain 2 E) (ha : ChainIn X a)
    (b : Chain 2 F) (hb : ChainIn Y b) :
    capTwo 2 (productTwo (normalizeTwo α) (normalizeTwo β)) (shuffle22 a b) =
      (∑ s ∈ a.support, (a s * normalizeTwo α s) • pushAlong (atLeft (lastVertex s)) 2 b) +
      (∑ t ∈ b.support, (b t * normalizeTwo β t) • pushAlong (atRight (lastVertex t)) 2 a) := by
  classical
  rw [shuffle22_sum]
  simp only [map_sum, map_smul]
  have h (s) (hs : s ∈ a.support) (t) (ht : t ∈ b.support) :=
    cap_shuffle22_simplex hα hβ s (ha s (Finsupp.mem_support_iff.mp hs))
      t (hb t (Finsupp.mem_support_iff.mp ht))
  simp only [pushAlong_sum, Finset.smul_sum, Finsupp.smul_single, smul_eq_mul]
  rw [Finset.sum_comm (s := b.support) (t := a.support), ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s hs
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t ht
  rw [h s hs t ht, stair_left, stair_right, smul_add]
  simp only [Finsupp.smul_single, smul_eq_mul]
  congr 2 <;> ring

end OMA.SegreChains
