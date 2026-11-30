import HodgeSegreHyperplane
import HodgeSurfaceCarriers

namespace OMA.SegreChains

open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles OMA.SegreProducts
open scoped BigOperators

variable {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]

noncomputable def chainValue {k : ℕ} (φ : Simplex k E → ℚ) : Chain k E →ₗ[ℚ] ℚ :=
  Finsupp.linearCombination ℚ φ

theorem chainValue_sum {k : ℕ} (φ : Simplex k E → ℚ) (c : Chain k E) :
    chainValue φ c = ∑ s ∈ c.support, c s * φ s := rfl

theorem chainValue_single {k : ℕ} (φ : Simplex k E → ℚ) (s : Simplex k E) (q : ℚ) :
    chainValue φ (Finsupp.single s q) = q * φ s := by simp [chainValue, smul_eq_mul]

theorem normalization_on_cycle (φ : Simplex 2 E → ℚ) (c : Chain 2 E) (hc : IsCycle c) :
    chainValue (normalizeTwo φ) c = chainValue φ c := by
  have h (a : Chain 2 E) : chainValue φ a - chainValue (normalizeTwo φ) a =
      chainValue (normalizationEdge φ) (boundary 1 a) := by
    classical
    induction a using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add]; linear_combination ha + hb
    | single s q =>
      rw [boundary_single, map_sum]
      simp only [chainValue_single, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty]
      change q * φ s - q * normalizeTwo φ s =
        q * (-1 : ℚ)^0 * normalizationEdge φ (simplexFace s 0) +
        (q * (-1 : ℚ)^1 * normalizationEdge φ (simplexFace s 1) +
        (q * (-1 : ℚ)^2 * normalizationEdge φ (simplexFace s 2) + 0))
      have e := normalization_coboundary φ s
      unfold coboundaryOne at e
      linear_combination q * e
  have e := h c
  rw [show boundary 1 c = 0 from hc, map_zero] at e
  exact (sub_eq_zero.mp e).symm

private noncomputable def ambientTwoBoundaries (Z : Set E) : Submodule ℚ (Chain 2 E) :=
  LinearMap.range ((boundary 2).comp (chainsIn Z 3).subtype)

private theorem modBoundaries_iff (Z : Set E) (u v : Chain 2 E) :
    (ambientTwoBoundaries Z).mkQ u = (ambientTwoBoundaries Z).mkQ v ↔
      ∃ b : Chain 3 E, ChainIn Z b ∧ boundary 2 b = u-v := by
  change (Submodule.Quotient.mk u : Chain 2 E ⧸ ambientTwoBoundaries Z) = Submodule.Quotient.mk v ↔ _
  rw [Submodule.Quotient.eq]
  constructor
  · rintro ⟨b,h⟩
    exact ⟨b.val,b.property,h⟩
  · rintro ⟨b,h,e⟩
    exact ⟨⟨b,h⟩,e⟩

/-- Collect the variable terminal vertices of the shuffle formula at two base points.
For each simplex it suffices to bound the difference of parallel ruling cycles.
Those bounding chains are supplied by the product prisms along paths. -/
theorem cap_shuffle22_rulings {X : Set E} {Y : Set F}
    {α : Simplex 2 E → ℚ} {β : Simplex 2 F → ℚ} (hα : IsTwoCocycleOn X α)
    (hβ : IsTwoCocycleOn Y β) (a : twoCycles X) (b : twoCycles Y) (x : E) (y : F)
    (Z : Set (E×F))
    (L : ∀ s ∈ a.val.support, ∃ d : Chain 3 (E×F), ChainIn Z d ∧
      boundary 2 d = pushAlong (atLeft (lastVertex s)) 2 b.val - pushAlong (atLeft x) 2 b.val)
    (R : ∀ t ∈ b.val.support, ∃ d : Chain 3 (E×F), ChainIn Z d ∧
      boundary 2 d = pushAlong (atRight (lastVertex t)) 2 a.val - pushAlong (atRight y) 2 a.val) :
    ∃ d : Chain 3 (E×F), ChainIn Z d ∧ boundary 2 d =
      capTwo 2 (productTwo (normalizeTwo α) (normalizeTwo β)) (shuffle22 a.val b.val) -
      (chainValue α a.val • pushAlong (atLeft x) 2 b.val +
       chainValue β b.val • pushAlong (atRight y) 2 a.val) := by
  let π := (ambientTwoBoundaries Z).mkQ
  apply (modBoundaries_iff _ _ _).mp
  rw [cap_shuffle22 hα hβ _ a.property.1 _ b.property.1]
  simp only [map_add, map_sum, map_smul]
  congr 1
  · calc
      _ = ∑ s ∈ a.val.support, (a.val s * normalizeTwo α s) • π (pushAlong (atLeft x) 2 b.val) := by
        apply Finset.sum_congr rfl
        intro s hs
        rw [(modBoundaries_iff _ _ _).mpr (L s hs)]
      _ = _ := by
        rw [← Finset.sum_smul, ← chainValue_sum, normalization_on_cycle α _ a.property.2]
  · calc
      _ = ∑ t ∈ b.val.support, (b.val t * normalizeTwo β t) • π (pushAlong (atRight y) 2 a.val) := by
        apply Finset.sum_congr rfl
        intro t ht
        rw [(modBoundaries_iff _ _ _).mpr (R t ht)]
      _ = _ := by
        rw [← Finset.sum_smul, ← chainValue_sum, normalization_on_cycle β _ b.property.2]

end OMA.SegreChains
